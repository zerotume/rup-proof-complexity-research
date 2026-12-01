import KernelBaseNode7

namespace RUPResearch.KernelBase

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

theorem r32 : RobS (PHP 5 4) 2 (↑u131586 : Set (Literal (Fin 5 × Fin 4))) := by
  refine rob_succ_vars r10 ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken u131586 u131586 ((0,0),false) (by decide +kernel) (by decide +kernel) r10)
  · exact Or.inl (branch_weaken u131586 u131594 ((0,1),false) (by decide +kernel) (by decide +kernel) r12)
  · exact Or.inl (branch_weaken u131586 u131618 ((0,2),false) (by decide +kernel) (by decide +kernel) (transport p0 p9 u131594 u131618 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken u131586 u131714 ((0,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p10 u131594 u131714 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken u131586 u131586 ((1,0),false) (by decide +kernel) (by decide +kernel) r10)
  · exact Or.inl (branch_weaken u131586 u133634 ((1,1),false) (by decide +kernel) (by decide +kernel) (transport p4 p5 u131594 u133634 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken u131586 u139778 ((1,2),false) (by decide +kernel) (by decide +kernel) (transport p4 p9 u131594 u139778 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken u131586 u164354 ((1,3),false) (by decide +kernel) (by decide +kernel) (transport p4 p10 u131594 u164354 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken u131586 u131586 ((2,0),false) (by decide +kernel) (by decide +kernel) r10)
  · exact Or.inl (branch_weaken u131586 u655874 ((2,1),false) (by decide +kernel) (by decide +kernel) (transport p6 p5 u131594 u655874 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken u131586 u2228738 ((2,2),false) (by decide +kernel) (by decide +kernel) (transport p6 p9 u131594 u2228738 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken u131586 u8520194 ((2,3),false) (by decide +kernel) (by decide +kernel) (transport p6 p10 u131594 u8520194 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken u131586 u33686018 ((3,0),false) (by decide +kernel) (by decide +kernel) r18)
  · exact Or.inl (branch_weaken u131586 u134349314 ((3,1),false) (by decide +kernel) (by decide +kernel) r19)
  · exact Or.inl (branch_weaken u131586 u537002498 ((3,2),false) (by decide +kernel) (by decide +kernel) (transport p0 p9 u134349314 u537002498 (by decide +kernel) r19))
  · exact Or.inl (branch_weaken u131586 u2147615234 ((3,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p10 u134349314 u2147615234 (by decide +kernel) r19))
  · exact Or.inl (branch_weaken u131586 u8590066178 ((4,0),false) (by decide +kernel) (by decide +kernel) (transport p28 p5 u33686018 u8590066178 (by decide +kernel) r18))
  · exact Or.inl (branch_weaken u131586 u34359869954 ((4,1),false) (by decide +kernel) (by decide +kernel) (transport p28 p5 u134349314 u34359869954 (by decide +kernel) r19))
  · exact Or.inl (branch_weaken u131586 u137439085058 ((4,2),false) (by decide +kernel) (by decide +kernel) (transport p28 p9 u134349314 u137439085058 (by decide +kernel) r19))
  · exact Or.inl (branch_weaken u131586 u549755945474 ((4,3),false) (by decide +kernel) (by decide +kernel) (transport p28 p10 u134349314 u549755945474 (by decide +kernel) r19))

theorem r33 : RobS (PHP 5 4) 2 (↑u524802 : Set (Literal (Fin 5 × Fin 4))) := by
  refine rob_succ_vars r11 ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken u524802 u524802 ((0,0),false) (by decide +kernel) (by decide +kernel) r11)
  · exact Or.inl (branch_weaken u524802 u524810 ((0,1),false) (by decide +kernel) (by decide +kernel) r14)
  · exact Or.inl (branch_weaken u524802 u524834 ((0,2),false) (by decide +kernel) (by decide +kernel) (transport p0 p9 u2097674 u524834 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken u524802 u524930 ((0,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p10 u2097674 u524930 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken u524802 u524802 ((1,0),false) (by decide +kernel) (by decide +kernel) r11)
  · exact Or.inl (branch_weaken u524802 u526850 ((1,1),false) (by decide +kernel) (by decide +kernel) (transport p4 p5 u524810 u526850 (by decide +kernel) r14))
  · exact Or.inl (branch_weaken u524802 u532994 ((1,2),false) (by decide +kernel) (by decide +kernel) (transport p4 p9 u2097674 u532994 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken u524802 u557570 ((1,3),false) (by decide +kernel) (by decide +kernel) (transport p4 p10 u2097674 u557570 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken u524802 u655874 ((2,0),false) (by decide +kernel) (by decide +kernel) (transport p6 p5 u131594 u655874 (by decide +kernel) r12))
  · exact Or.inl (branch_weaken u524802 u524802 ((2,1),false) (by decide +kernel) (by decide +kernel) r11)
  · exact Or.inl (branch_weaken u524802 u2621954 ((2,2),false) (by decide +kernel) (by decide +kernel) (transport p6 p17 u2105354 u2621954 (by decide +kernel) r13))
  · exact Or.inl (branch_weaken u524802 u8913410 ((2,3),false) (by decide +kernel) (by decide +kernel) (transport p6 p18 u2105354 u8913410 (by decide +kernel) r13))
  · exact Or.inl (branch_weaken u524802 u34079234 ((3,0),false) (by decide +kernel) (by decide +kernel) (transport p15 p5 u134349314 u34079234 (by decide +kernel) r19))
  · exact Or.inl (branch_weaken u524802 u134742530 ((3,1),false) (by decide +kernel) (by decide +kernel) r20)
  · exact Or.inl (branch_weaken u524802 u537395714 ((3,2),false) (by decide +kernel) (by decide +kernel) r21)
  · exact Or.inl (branch_weaken u524802 u2148008450 ((3,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p14 u537395714 u2148008450 (by decide +kernel) r21))
  · exact Or.inl (branch_weaken u524802 u8590459394 ((4,0),false) (by decide +kernel) (by decide +kernel) (transport p16 p5 u134349314 u8590459394 (by decide +kernel) r19))
  · exact Or.inl (branch_weaken u524802 u34360263170 ((4,1),false) (by decide +kernel) (by decide +kernel) (transport p28 p5 u134742530 u34360263170 (by decide +kernel) r20))
  · exact Or.inl (branch_weaken u524802 u137439478274 ((4,2),false) (by decide +kernel) (by decide +kernel) (transport p28 p5 u537395714 u137439478274 (by decide +kernel) r21))
  · exact Or.inl (branch_weaken u524802 u549756338690 ((4,3),false) (by decide +kernel) (by decide +kernel) (transport p28 p14 u537395714 u549756338690 (by decide +kernel) r21))

theorem r34 : RobS (PHP 5 4) 2 (↑u2099202 : Set (Literal (Fin 5 × Fin 4))) := by
  refine rob_succ_vars r15 ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken u2099202 u2099202 ((0,0),false) (by decide +kernel) (by decide +kernel) r15)
  · exact Or.inl (branch_weaken u2099202 u2099210 ((0,1),false) (by decide +kernel) (by decide +kernel) (transport p0 p1 u2097674 u2099210 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken u2099202 u2099234 ((0,2),false) (by decide +kernel) (by decide +kernel) (transport p11 p2 u2097674 u2099234 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken u2099202 u2099330 ((0,3),false) (by decide +kernel) (by decide +kernel) (transport p0 p10 u8396810 u2099330 (by decide +kernel) r17))
  · exact Or.inl (branch_weaken u2099202 u2099714 ((1,0),false) (by decide +kernel) (by decide +kernel) (transport p4 p5 u2097674 u2099714 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken u2099202 u2099202 ((1,1),false) (by decide +kernel) (by decide +kernel) r15)
  · exact Or.inl (branch_weaken u2099202 u2107394 ((1,2),false) (by decide +kernel) (by decide +kernel) (transport p19 p32 u2097674 u2107394 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken u2099202 u2131970 ((1,3),false) (by decide +kernel) (by decide +kernel) (transport p4 p18 u8396810 u2131970 (by decide +kernel) r17))
  · exact Or.inl (branch_weaken u2099202 u2230274 ((2,0),false) (by decide +kernel) (by decide +kernel) (transport p6 p9 u2097674 u2230274 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken u2099202 u2623490 ((2,1),false) (by decide +kernel) (by decide +kernel) (transport p33 p17 u2097674 u2623490 (by decide +kernel) r16))
  · exact Or.inl (branch_weaken u2099202 u2099202 ((2,2),false) (by decide +kernel) (by decide +kernel) r15)
  · exact Or.inl (branch_weaken u2099202 u10487810 ((2,3),false) (by decide +kernel) (by decide +kernel) (transport p6 p26 u8396810 u10487810 (by decide +kernel) r17))
  · exact Or.inl (branch_weaken u2099202 u35653634 ((3,0),false) (by decide +kernel) (by decide +kernel) (transport p12 p5 u537395714 u35653634 (by decide +kernel) r21))
  · exact Or.inl (branch_weaken u2099202 u136316930 ((3,1),false) (by decide +kernel) (by decide +kernel) (transport p20 p1 u537395714 u136316930 (by decide +kernel) r21))
  · exact Or.inl (branch_weaken u2099202 u538970114 ((3,2),false) (by decide +kernel) (by decide +kernel) (transport p34 p2 u537395714 u538970114 (by decide +kernel) r21))
  · exact Or.inl (branch_weaken u2099202 u2149582850 ((3,3),false) (by decide +kernel) (by decide +kernel) r22)
  · exact Or.inl (branch_weaken u2099202 u8592033794 ((4,0),false) (by decide +kernel) (by decide +kernel) (transport p13 p5 u537395714 u8592033794 (by decide +kernel) r21))
  · exact Or.inl (branch_weaken u2099202 u34361837570 ((4,1),false) (by decide +kernel) (by decide +kernel) (transport p21 p1 u537395714 u34361837570 (by decide +kernel) r21))
  · exact Or.inl (branch_weaken u2099202 u137441052674 ((4,2),false) (by decide +kernel) (by decide +kernel) (transport p35 p2 u537395714 u137441052674 (by decide +kernel) r21))
  · exact Or.inl (branch_weaken u2099202 u549757913090 ((4,3),false) (by decide +kernel) (by decide +kernel) (transport p28 p5 u2149582850 u549757913090 (by decide +kernel) r22))

theorem r35 : RobS (PHP 5 4) 2 (↑u551911719018 : Set (Literal (Fin 5 × Fin 4))) := by
  refine rob_succ_vars r23 ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken u551911719018 u551911719018 ((0,0),false) (by decide +kernel) (by decide +kernel) r23)
  · exact Or.inl (branch_weaken u551911719018 u551911719018 ((0,1),false) (by decide +kernel) (by decide +kernel) r23)
  · exact Or.inl (branch_weaken u551911719018 u551911719018 ((0,2),false) (by decide +kernel) (by decide +kernel) r23)
  · exact Or.inr (branch_weaken u551911719018 u551911719018 ((0,3),true) (by decide +kernel) (by decide +kernel) r23)
  · exact Or.inl (branch_weaken u551911719018 u551911719530 ((1,0),false) (by decide +kernel) (by decide +kernel) r24)
  · exact Or.inl (branch_weaken u551911719018 u551911721066 ((1,1),false) (by decide +kernel) (by decide +kernel) (transport p0 p1 u551911719530 u551911721066 (by decide +kernel) r24))
  · exact Or.inl (branch_weaken u551911719018 u551911727210 ((1,2),false) (by decide +kernel) (by decide +kernel) (transport p0 p2 u551911719530 u551911727210 (by decide +kernel) r24))
  · exact Or.inl (branch_weaken u551911719018 u551911719018 ((1,3),false) (by decide +kernel) (by decide +kernel) r23)
  · exact Or.inl (branch_weaken u551911719018 u551911850090 ((2,0),false) (by decide +kernel) (by decide +kernel) (transport p11 p5 u551911719530 u551911850090 (by decide +kernel) r24))
  · exact Or.inl (branch_weaken u551911719018 u551912243306 ((2,1),false) (by decide +kernel) (by decide +kernel) (transport p11 p1 u551911719530 u551912243306 (by decide +kernel) r24))
  · exact Or.inl (branch_weaken u551911719018 u551913816170 ((2,2),false) (by decide +kernel) (by decide +kernel) (transport p11 p2 u551911719530 u551913816170 (by decide +kernel) r24))
  · exact Or.inl (branch_weaken u551911719018 u551911719018 ((2,3),false) (by decide +kernel) (by decide +kernel) r23)
  · exact Or.inl (branch_weaken u551911719018 u551945273450 ((3,0),false) (by decide +kernel) (by decide +kernel) (transport p12 p5 u551911719530 u551945273450 (by decide +kernel) r24))
  · exact Or.inl (branch_weaken u551911719018 u552045936746 ((3,1),false) (by decide +kernel) (by decide +kernel) (transport p12 p1 u551911719530 u552045936746 (by decide +kernel) r24))
  · exact Or.inl (branch_weaken u551911719018 u552448589930 ((3,2),false) (by decide +kernel) (by decide +kernel) (transport p12 p2 u551911719530 u552448589930 (by decide +kernel) r24))
  · exact Or.inl (branch_weaken u551911719018 u551911719018 ((3,3),false) (by decide +kernel) (by decide +kernel) r23)
  · exact Or.inl (branch_weaken u551911719018 u560501653610 ((4,0),false) (by decide +kernel) (by decide +kernel) (transport p13 p5 u551911719530 u560501653610 (by decide +kernel) r24))
  · exact Or.inl (branch_weaken u551911719018 u586271457386 ((4,1),false) (by decide +kernel) (by decide +kernel) (transport p13 p1 u551911719530 u586271457386 (by decide +kernel) r24))
  · exact Or.inl (branch_weaken u551911719018 u689350672490 ((4,2),false) (by decide +kernel) (by decide +kernel) (transport p13 p2 u551911719530 u689350672490 (by decide +kernel) r24))
  · exact Or.inl (branch_weaken u551911719018 u551911719018 ((4,3),false) (by decide +kernel) (by decide +kernel) r23)

end RUPResearch.KernelBase
