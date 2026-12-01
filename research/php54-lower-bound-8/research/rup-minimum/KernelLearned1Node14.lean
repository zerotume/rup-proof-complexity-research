import KernelLearned1Node13

namespace RUPResearch.KernelLearned1

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

theorem r112 : RobS (insert first (PHP 5 4)) 2 (↑a32808 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a32808 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32808 a551911719018 (by decide +kernel) r76)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32808 a551911719018 ((0,0),false) (by decide +kernel) (by decide +kernel) r76)
  · exact Or.inl (branch_weaken a32808 a32808 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32808 a32808 ((0,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32808 a8623653545 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a8623622825 a8623653545 (by decide +kernel) (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a32808 a33320 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0312 first a40970 a33320 (by decide +kernel) (by decide +kernel) r35))
  · exact Or.inl (branch_weaken a32808 a34856 ((1,1),false) (by decide +kernel) (by decide +kernel) r33)
  · exact Or.inl (branch_weaken a32808 a41000 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a34856 a41000 (by decide +kernel) (by decide +kernel) r33))
  · exact Or.inl (branch_weaken a32808 a32808 ((1,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32808 a163880 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a8398850 a163880 (by decide +kernel) (by decide +kernel) r70))
  · exact Or.inl (branch_weaken a32808 a557096 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a8390696 a557096 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a32808 a2129960 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0213 first a8390696 a2129960 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a32808 a8421416 ((2,3),false) (by decide +kernel) (by decide +kernel) r55)
  · exact Or.inl (branch_weaken a32808 a33587240 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_30124 p4_0123 first a8398850 a33587240 (by decide +kernel) (by decide +kernel) r70))
  · exact Or.inl (branch_weaken a32808 a134250536 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a8390696 a134250536 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a32808 a536903720 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0213 first a8390696 a536903720 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a32808 a2147516456 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a8421416 a2147516456 (by decide +kernel) (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a32808 a8589967400 ((4,0),false) (by decide +kernel) (by decide +kernel) r29)
  · exact Or.inl (branch_weaken a32808 a34359771176 ((4,1),false) (by decide +kernel) (by decide +kernel) r23)
  · exact Or.inl (branch_weaken a32808 a137438986280 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a34359771176 a137438986280 (by decide +kernel) (by decide +kernel) r23))
  · exact Or.inl (branch_weaken a32808 a549755846696 ((4,3),false) (by decide +kernel) (by decide +kernel) r21)

theorem r113 : RobS (insert first (PHP 5 4)) 2 (↑a8202 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8202 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8202 a551911727210 (by decide +kernel) (learned_transport p5_01234 p4_0213 first a551911721066 a551911727210 (by decide +kernel) (by decide +kernel) r85))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8202 a8202 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8202 a8202 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8202 a551911727210 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a551911721066 a551911727210 (by decide +kernel) (by decide +kernel) r85))
  · exact Or.inl (branch_weaken a8202 a137977929882 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a551911719018 a137977929882 (by decide +kernel) (by decide +kernel) r76))
  · exact Or.inl (branch_weaken a8202 a8714 ((1,0),false) (by decide +kernel) (by decide +kernel) r36)
  · exact Or.inl (branch_weaken a8202 a10250 ((1,1),false) (by decide +kernel) (by decide +kernel) r34)
  · exact Or.inl (branch_weaken a8202 a8202 ((1,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8202 a40970 ((1,3),false) (by decide +kernel) (by decide +kernel) r35)
  · exact Or.inl (branch_weaken a8202 a139274 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a2097674 a139274 (by decide +kernel) (by decide +kernel) r69))
  · exact Or.inl (branch_weaken a8202 a532490 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a2099210 a532490 (by decide +kernel) (by decide +kernel) r61))
  · exact Or.inl (branch_weaken a8202 a2105354 ((2,2),false) (by decide +kernel) (by decide +kernel) r56)
  · exact Or.inl (branch_weaken a8202 a8396810 ((2,3),false) (by decide +kernel) (by decide +kernel) r62)
  · exact Or.inl (branch_weaken a8202 a33562634 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a2097674 a33562634 (by decide +kernel) (by decide +kernel) r69))
  · exact Or.inl (branch_weaken a8202 a134225930 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a2099210 a134225930 (by decide +kernel) (by decide +kernel) r61))
  · exact Or.inl (branch_weaken a8202 a536879114 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a2105354 a536879114 (by decide +kernel) (by decide +kernel) r56))
  · exact Or.inl (branch_weaken a8202 a2147491850 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a8396810 a2147491850 (by decide +kernel) (by decide +kernel) r62))
  · exact Or.inl (branch_weaken a8202 a8589942794 ((4,0),false) (by decide +kernel) (by decide +kernel) r27)
  · exact Or.inl (branch_weaken a8202 a34359746570 ((4,1),false) (by decide +kernel) (by decide +kernel) r24)
  · exact Or.inl (branch_weaken a8202 a137438961674 ((4,2),false) (by decide +kernel) (by decide +kernel) r22)
  · exact Or.inl (branch_weaken a8202 a549755822090 ((4,3),false) (by decide +kernel) (by decide +kernel) r25)

theorem r114 : RobS (insert first (PHP 5 4)) 2 (↑a10242 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a10242 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10242 a10250 (by decide +kernel) r34)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10242 a10242 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10242 a10250 ((0,1),false) (by decide +kernel) (by decide +kernel) r34)
  · exact Or.inl (branch_weaken a10242 a10274 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a10250 a10274 (by decide +kernel) (by decide +kernel) r34))
  · exact Or.inl (branch_weaken a10242 a10370 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a40970 a10370 (by decide +kernel) (by decide +kernel) r35))
  · exact Or.inl (branch_weaken a10242 a551911713410 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911719530 a551911713410 (by decide +kernel) (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a10242 a10242 ((1,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10242 a10242 ((1,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10242 a8623663362 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r77))
  · exact Or.inl (branch_weaken a10242 a141314 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a2621954 a141314 (by decide +kernel) (by decide +kernel) r57))
  · exact Or.inl (branch_weaken a10242 a534530 ((2,1),false) (by decide +kernel) (by decide +kernel) r68)
  · exact Or.inl (branch_weaken a10242 a2107394 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a534530 a2107394 (by decide +kernel) (by decide +kernel) r68))
  · exact Or.inl (branch_weaken a10242 a8398850 ((2,3),false) (by decide +kernel) (by decide +kernel) r70)
  · exact Or.inl (branch_weaken a10242 a33564674 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a2621954 a33564674 (by decide +kernel) (by decide +kernel) r57))
  · exact Or.inl (branch_weaken a10242 a134227970 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a534530 a134227970 (by decide +kernel) (by decide +kernel) r68))
  · exact Or.inl (branch_weaken a10242 a536881154 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0213 first a534530 a536881154 (by decide +kernel) (by decide +kernel) r68))
  · exact Or.inl (branch_weaken a10242 a2147493890 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a8398850 a2147493890 (by decide +kernel) (by decide +kernel) r70))
  · exact Or.inl (branch_weaken a10242 a8589944834 ((4,0),false) (by decide +kernel) (by decide +kernel) r26)
  · exact Or.inl (branch_weaken a10242 a34359748610 ((4,1),false) (by decide +kernel) (by decide +kernel) r28)
  · exact Or.inl (branch_weaken a10242 a137438963714 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a34359748610 a137438963714 (by decide +kernel) (by decide +kernel) r28))
  · exact Or.inl (branch_weaken a10242 a549755824130 ((4,3),false) (by decide +kernel) (by decide +kernel) r30)

theorem r115 : RobS (insert first (PHP 5 4)) 2 (↑a526344 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a526344 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a526344 a526346 (by decide +kernel) r53)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a526344 a526346 ((0,0),false) (by decide +kernel) (by decide +kernel) r53)
  · exact Or.inl (branch_weaken a526344 a526344 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a526344 a526376 ((0,2),false) (by decide +kernel) (by decide +kernel) r52)
  · exact Or.inl (branch_weaken a526344 a526472 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a526376 a526472 (by decide +kernel) (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a526344 a526856 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a526346 a526856 (by decide +kernel) (by decide +kernel) r53))
  · exact Or.inl (branch_weaken a526344 a526344 ((1,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a526344 a534536 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a526376 a534536 (by decide +kernel) (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a526344 a559112 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0132 first a526376 a559112 (by decide +kernel) (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a526344 a657416 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a526346 a657416 (by decide +kernel) (by decide +kernel) r53))
  · exact Or.inl (branch_weaken a526344 a526344 ((2,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a526344 a2623496 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a526376 a2623496 (by decide +kernel) (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a526344 a8914952 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0132 first a526376 a8914952 (by decide +kernel) (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a526344 a34080776 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_30124 p4_0123 first a134744066 a34080776 (by decide +kernel) (by decide +kernel) r74))
  · exact Or.inl (branch_weaken a526344 a134744072 ((3,1),false) (by decide +kernel) (by decide +kernel) r71)
  · exact Or.inl (branch_weaken a526344 a537397256 ((3,2),false) (by decide +kernel) (by decide +kernel) r73)
  · exact Or.inl (branch_weaken a526344 a2148009992 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a537397256 a2148009992 (by decide +kernel) (by decide +kernel) r73))
  · exact Or.inl (branch_weaken a526344 a8590460936 ((4,0),false) (by decide +kernel) (by decide +kernel) r40)
  · exact Or.inl (branch_weaken a526344 a34360264712 ((4,1),false) (by decide +kernel) (by decide +kernel) r37)
  · exact Or.inl (branch_weaken a526344 a137439479816 ((4,2),false) (by decide +kernel) (by decide +kernel) r38)
  · exact Or.inl (branch_weaken a526344 a549756340232 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a137439479816 a549756340232 (by decide +kernel) (by decide +kernel) r38))

theorem r116 : RobS (insert first (PHP 5 4)) 2 (↑a131586 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a131586 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a131586 a131594 (by decide +kernel) r54)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a131586 a131586 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131586 a131594 ((0,1),false) (by decide +kernel) (by decide +kernel) r54)
  · exact Or.inl (branch_weaken a131586 a131618 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a131594 a131618 (by decide +kernel) (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a131586 a131714 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a131594 a131714 (by decide +kernel) (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a131586 a131586 ((1,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131586 a133634 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a131594 a133634 (by decide +kernel) (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a131586 a139778 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a131594 a139778 (by decide +kernel) (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a131586 a164354 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0312 first a131594 a164354 (by decide +kernel) (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a131586 a131586 ((2,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131586 a655874 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a131594 a655874 (by decide +kernel) (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a131586 a2228738 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0213 first a131594 a2228738 (by decide +kernel) (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a131586 a8520194 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0312 first a131594 a8520194 (by decide +kernel) (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a131586 a33686018 ((3,0),false) (by decide +kernel) (by decide +kernel) r72)
  · exact Or.inl (branch_weaken a131586 a134349314 ((3,1),false) (by decide +kernel) (by decide +kernel) r75)
  · exact Or.inl (branch_weaken a131586 a537002498 ((3,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a134349314 a537002498 (by decide +kernel) (by decide +kernel) r75))
  · exact Or.inl (branch_weaken a131586 a2147615234 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a134349314 a2147615234 (by decide +kernel) (by decide +kernel) r75))
  · exact Or.inl (branch_weaken a131586 a8590066178 ((4,0),false) (by decide +kernel) (by decide +kernel) r39)
  · exact Or.inl (branch_weaken a131586 a34359869954 ((4,1),false) (by decide +kernel) (by decide +kernel) r41)
  · exact Or.inl (branch_weaken a131586 a137439085058 ((4,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a34359869954 a137439085058 (by decide +kernel) (by decide +kernel) r41))
  · exact Or.inl (branch_weaken a131586 a549755945474 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a34359869954 a549755945474 (by decide +kernel) (by decide +kernel) r41))

theorem r117 : RobS (insert first (PHP 5 4)) 2 (↑a2099208 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a2099208 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2099208 a2099210 (by decide +kernel) r61)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2099208 a2099210 ((0,0),false) (by decide +kernel) (by decide +kernel) r61)
  · exact Or.inl (branch_weaken a2099208 a2099208 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2099208 a2099240 ((0,2),false) (by decide +kernel) (by decide +kernel) r58)
  · exact Or.inl (branch_weaken a2099208 a2099336 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a8390696 a2099336 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a2099208 a2099720 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2099210 a2099720 (by decide +kernel) (by decide +kernel) r61))
  · exact Or.inl (branch_weaken a2099208 a2099208 ((1,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2099208 a2107400 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2099240 a2107400 (by decide +kernel) (by decide +kernel) r58))
  · exact Or.inl (branch_weaken a2099208 a2131976 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0132 first a8390696 a2131976 (by decide +kernel) (by decide +kernel) r60))
  · exact Or.inl (branch_weaken a2099208 a2230280 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0213 first a2105354 a2230280 (by decide +kernel) (by decide +kernel) r56))
  · exact Or.inl (branch_weaken a2099208 a2623496 ((2,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a526376 a2623496 (by decide +kernel) (by decide +kernel) r52))
  · exact Or.inl (branch_weaken a2099208 a2099208 ((2,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2099208 a10487816 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0231 first a8421416 a10487816 (by decide +kernel) (by decide +kernel) r55))
  · exact Or.inl (branch_weaken a2099208 a35653640 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_30124 p4_0123 first a537397250 a35653640 (by decide +kernel) (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a2099208 a136316936 ((3,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a537397256 a136316936 (by decide +kernel) (by decide +kernel) r73))
  · exact Or.inl (branch_weaken a2099208 a538970120 ((3,2),false) (by decide +kernel) (by decide +kernel) r80)
  · exact Or.inl (branch_weaken a2099208 a2149582856 ((3,3),false) (by decide +kernel) (by decide +kernel) r82)
  · exact Or.inl (branch_weaken a2099208 a8592033800 ((4,0),false) (by decide +kernel) (by decide +kernel) r49)
  · exact Or.inl (branch_weaken a2099208 a34361837576 ((4,1),false) (by decide +kernel) (by decide +kernel) r42)
  · exact Or.inl (branch_weaken a2099208 a137441052680 ((4,2),false) (by decide +kernel) (by decide +kernel) r43)
  · exact Or.inl (branch_weaken a2099208 a549757913096 ((4,3),false) (by decide +kernel) (by decide +kernel) r44)

theorem r118 : RobS (insert first (PHP 5 4)) 2 (↑a526338 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a526338 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a526338 a526346 (by decide +kernel) r53)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a526338 a526338 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a526338 a526346 ((0,1),false) (by decide +kernel) (by decide +kernel) r53)
  · exact Or.inl (branch_weaken a526338 a526370 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a2105354 a526370 (by decide +kernel) (by decide +kernel) r56))
  · exact Or.inl (branch_weaken a526338 a526466 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a2105354 a526466 (by decide +kernel) (by decide +kernel) r56))
  · exact Or.inl (branch_weaken a526338 a526850 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a524810 a526850 (by decide +kernel) (by decide +kernel) r59))
  · exact Or.inl (branch_weaken a526338 a526338 ((1,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a526338 a534530 ((1,2),false) (by decide +kernel) (by decide +kernel) r68)
  · exact Or.inl (branch_weaken a526338 a559106 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a534530 a559106 (by decide +kernel) (by decide +kernel) r68))
  · exact Or.inl (branch_weaken a526338 a657410 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a524810 a657410 (by decide +kernel) (by decide +kernel) r59))
  · exact Or.inl (branch_weaken a526338 a526338 ((2,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a526338 a2623490 ((2,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0123 first a534530 a2623490 (by decide +kernel) (by decide +kernel) r68))
  · exact Or.inl (branch_weaken a526338 a8914946 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_02134 p4_0132 first a534530 a8914946 (by decide +kernel) (by decide +kernel) r68))
  · exact Or.inl (branch_weaken a526338 a34080770 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_03124 p4_0123 first a134742530 a34080770 (by decide +kernel) (by decide +kernel) r81))
  · exact Or.inl (branch_weaken a526338 a134744066 ((3,1),false) (by decide +kernel) (by decide +kernel) r74)
  · exact Or.inl (branch_weaken a526338 a537397250 ((3,2),false) (by decide +kernel) (by decide +kernel) r83)
  · exact Or.inl (branch_weaken a526338 a2148009986 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a537397250 a2148009986 (by decide +kernel) (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a526338 a8590460930 ((4,0),false) (by decide +kernel) (by decide +kernel) r47)
  · exact Or.inl (branch_weaken a526338 a34360264706 ((4,1),false) (by decide +kernel) (by decide +kernel) r45)
  · exact Or.inl (branch_weaken a526338 a137439479810 ((4,2),false) (by decide +kernel) (by decide +kernel) r50)
  · exact Or.inl (branch_weaken a526338 a549756340226 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a137439479810 a549756340226 (by decide +kernel) (by decide +kernel) r50))

theorem r119 : RobS (insert first (PHP 5 4)) 2 (↑a524802 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a524802 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524802 a524810 (by decide +kernel) r59)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524802 a524802 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524802 a524810 ((0,1),false) (by decide +kernel) (by decide +kernel) r59)
  · exact Or.inl (branch_weaken a524802 a524834 ((0,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0213 first a2097674 a524834 (by decide +kernel) (by decide +kernel) r69))
  · exact Or.inl (branch_weaken a524802 a524930 ((0,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0312 first a2097674 a524930 (by decide +kernel) (by decide +kernel) r69))
  · exact Or.inl (branch_weaken a524802 a524802 ((1,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524802 a526850 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a524810 a526850 (by decide +kernel) (by decide +kernel) r59))
  · exact Or.inl (branch_weaken a524802 a532994 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0213 first a2097674 a532994 (by decide +kernel) (by decide +kernel) r69))
  · exact Or.inl (branch_weaken a524802 a557570 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0312 first a2097674 a557570 (by decide +kernel) (by decide +kernel) r69))
  · exact Or.inl (branch_weaken a524802 a655874 ((2,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_20134 p4_0123 first a131594 a655874 (by decide +kernel) (by decide +kernel) r54))
  · exact Or.inl (branch_weaken a524802 a524802 ((2,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524802 a2621954 ((2,2),false) (by decide +kernel) (by decide +kernel) r57)
  · exact Or.inl (branch_weaken a524802 a8913410 ((2,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a2621954 a8913410 (by decide +kernel) (by decide +kernel) r57))
  · exact Or.inl (branch_weaken a524802 a34079234 ((3,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01324 p4_0123 first a134349314 a34079234 (by decide +kernel) (by decide +kernel) r75))
  · exact Or.inl (branch_weaken a524802 a134742530 ((3,1),false) (by decide +kernel) (by decide +kernel) r81)
  · exact Or.inl (branch_weaken a524802 a537395714 ((3,2),false) (by decide +kernel) (by decide +kernel) r84)
  · exact Or.inl (branch_weaken a524802 a2148008450 ((3,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a537395714 a2148008450 (by decide +kernel) (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a524802 a8590459394 ((4,0),false) (by decide +kernel) (by decide +kernel) r46)
  · exact Or.inl (branch_weaken a524802 a34360263170 ((4,1),false) (by decide +kernel) (by decide +kernel) r48)
  · exact Or.inl (branch_weaken a524802 a137439478274 ((4,2),false) (by decide +kernel) (by decide +kernel) r51)
  · exact Or.inl (branch_weaken a524802 a549756338690 ((4,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_01234 p4_0132 first a137439478274 a549756338690 (by decide +kernel) (by decide +kernel) r51))

#print axioms r119

end RUPResearch.KernelLearned1
