import KernelDominance7Node1

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a550292815880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((4,3),false)}

def a550292815882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((3,2),false),((4,3),false)}

def a550292815912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((3,2),false),((4,3),false)}

def a550292816008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((3,2),false),((4,3),false)}

def a550292816392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,0),false),((3,2),false),((4,3),false)}

def a550292817928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((3,2),false),((4,3),false)}

def a550292824072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,2),false),((4,3),false)}

def a550292848648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,2),false),((4,3),false)}

def a550293340168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((3,2),false),((4,3),false)}

def a550294913032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((3,2),false),((4,3),false)}

def a550301204488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((3,2),false),((4,3),false)}

def a550326370312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,0),false),((3,2),false),((4,3),false)}

def a550427033608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false),((3,2),false),((4,3),false)}

def a552440299528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((3,3),false),((4,3),false)}

def a558882750472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((4,0),false),((4,3),false)}

def a584652554248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((4,1),false),((4,3),false)}

def a687731769352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((4,2),false),((4,3),false)}

theorem r32 : RobS (insert first (PHP 5 4)) 1 (↑a550292815880 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a550292815880 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a550292815880 a550292815882 (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292815882) ((2,3),true) ((3,3),true) (good_php_transport p5_02341 p4_0123 RUPResearch.KernelBase.u2149581322 a550292815882 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a550292815880 a550292815882 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292815882) ((2,3),true) ((3,3),true) (good_php_transport p5_02341 p4_0123 RUPResearch.KernelBase.u2149581322 a550292815882 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a550292815880 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292815880 a550292815912 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292815912) ((2,3),true) ((3,3),true) (good_php_transport p5_03241 p4_2103 RUPResearch.KernelBase.u2149581322 a550292815912 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a550292816008 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292816008) ((2,3),true) ((3,3),true) (good_php_transport p5_04231 p4_3102 RUPResearch.KernelBase.u2149581322 a550292816008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a550292816392 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292816392) ((2,3),true) ((3,3),true) (good_php_transport p5_12034 p4_0123 RUPResearch.KernelBase.u550293209602 a550292816392 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a550292817928 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292817928) ((2,3),true) ((3,3),true) (good_php_transport p5_01234 p4_1023 RUPResearch.KernelBase.u550293209602 a550292817928 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a550292824072 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292824072) ((2,3),true) ((3,3),true) (good_php_transport p5_13204 p4_2013 RUPResearch.KernelBase.u550293209602 a550292824072 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a550292848648 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550292848648) ((2,3),true) ((3,3),true) (good_php_transport p5_14203 p4_3012 RUPResearch.KernelBase.u550293209602 a550292848648 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a550292815880 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292815880 a550293340168 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550293340168) ((2,3),true) ((3,3),true) (good_php_transport p5_20341 p4_1023 RUPResearch.KernelBase.u2149581322 a550293340168 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a550294913032 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550294913032) ((2,3),true) ((3,3),true) (good_php_transport p5_23041 p4_2013 RUPResearch.KernelBase.u2149581322 a550294913032 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a550301204488 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550301204488) ((3,3),true) ((4,1),false) (good_php_transport p5_24031 p4_3012 RUPResearch.KernelBase.u2149581322 a550301204488 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a550326370312 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550326370312) ((2,3),true) ((3,3),true) (good_php_transport p5_32041 p4_0213 RUPResearch.KernelBase.u2149581322 a550326370312 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a550427033608 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550427033608) ((2,3),true) ((3,3),true) (good_php_transport p5_30241 p4_1203 RUPResearch.KernelBase.u2149581322 a550427033608 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a550292815880 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292815880 a552440299528 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552440299528) ((2,3),true) ((4,1),false) (good_php_transport p5_34201 p4_3201 RUPResearch.KernelBase.u2149581322 a552440299528 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a558882750472 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558882750472) ((2,3),true) ((3,3),true) (good_php_transport p5_42031 p4_0312 RUPResearch.KernelBase.u2149581322 a558882750472 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a584652554248 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584652554248) ((4,1),false) ((4,1),false) (good_php_transport p5_40231 p4_1302 RUPResearch.KernelBase.u2149581322 a584652554248 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a687731769352 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687731769352) ((2,3),true) ((3,3),true) (good_php_transport p5_43201 p4_2301 RUPResearch.KernelBase.u2149581322 a687731769352 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550292815880 a550292815880 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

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

theorem r33 : RobS (insert first (PHP 5 4)) 1 (↑a137480896520 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137480896520 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137480896520 a137480896522 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480896522) ((3,2),true) ((3,3),true) (good_php_transport p5_03421 p4_0123 RUPResearch.KernelBase.u2149581322 a137480896522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137480896520 a137480896522 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480896522) ((3,2),true) ((3,3),true) (good_php_transport p5_03421 p4_0123 RUPResearch.KernelBase.u2149581322 a137480896522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137480896520 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137480896520 a137480896552 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480896552) ((3,2),true) ((3,3),true) (good_php_transport p5_04321 p4_2103 RUPResearch.KernelBase.u2149581322 a137480896552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137480896648 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480896648) ((3,2),true) ((3,3),true) (good_php_transport p5_02341 p4_3102 RUPResearch.KernelBase.u2149581322 a137480896648 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137480897032 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480897032) ((3,2),true) ((3,3),true) (good_php_transport p5_13042 p4_0123 RUPResearch.KernelBase.u550293209602 a137480897032 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137480898568 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480898568) ((3,2),true) ((3,3),true) (good_php_transport p5_01342 p4_1023 RUPResearch.KernelBase.u550293209602 a137480898568 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137480904712 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480904712) ((3,2),true) ((3,3),true) (good_php_transport p5_14302 p4_2013 RUPResearch.KernelBase.u550293209602 a137480904712 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137480929288 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480929288) ((3,2),true) ((3,3),true) (good_php_transport p5_12304 p4_3012 RUPResearch.KernelBase.u550293209602 a137480929288 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137481027592 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137481027592) ((3,2),true) ((3,3),true) (good_php_transport p5_23041 p4_0312 RUPResearch.KernelBase.u2149581322 a137481027592 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137481420808 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137481420808) ((3,2),true) ((3,3),true) (good_php_transport p5_20341 p4_1302 RUPResearch.KernelBase.u2149581322 a137481420808 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137482993672 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137482993672) ((3,2),true) ((3,3),true) (good_php_transport p5_24301 p4_2301 RUPResearch.KernelBase.u2149581322 a137482993672 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137480896520 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137480896520 a137480896520 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137480896520 a137615114248 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137615114248) ((3,2),true) ((3,3),true) (good_php_transport p5_30421 p4_1023 RUPResearch.KernelBase.u2149581322 a137615114248 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a138017767432 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138017767432) ((3,3),true) ((4,1),false) (good_php_transport p5_34021 p4_2013 RUPResearch.KernelBase.u2149581322 a138017767432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a139628380168 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139628380168) ((3,2),true) ((4,1),false) (good_php_transport p5_32041 p4_3012 RUPResearch.KernelBase.u2149581322 a139628380168 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a146070831112 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146070831112) ((3,2),true) ((3,3),true) (good_php_transport p5_43021 p4_0213 RUPResearch.KernelBase.u2149581322 a146070831112 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a171840634888 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171840634888) ((4,1),false) ((4,1),false) (good_php_transport p5_40321 p4_1203 RUPResearch.KernelBase.u2149581322 a171840634888 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137480896520 a137480896520 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137480896520 a687236710408 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687236710408) ((3,2),true) ((3,3),true) (good_php_transport p5_42301 p4_3201 RUPResearch.KernelBase.u2149581322 a687236710408 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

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

def a43494932488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,2),false),((4,0),false),((4,1),false)}

def a45642416136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a146574147592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,2),false),((4,0),false),((4,2),false)}

def a558891008008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,2),false),((4,0),false),((4,3),false)}

theorem r34 : RobS (insert first (PHP 5 4)) 1 (↑a9135194120 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a9135194120 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a9135194120 a9135194122 (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135194122) ((3,3),true) ((4,1),false) (good_php_transport p5_04321 p4_0123 RUPResearch.KernelBase.u2149581322 a9135194122 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a9135194120 a9135194122 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135194122) ((3,3),true) ((4,1),false) (good_php_transport p5_04321 p4_0123 RUPResearch.KernelBase.u2149581322 a9135194122 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a9135194120 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9135194120 a9135194152 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135194152) ((3,3),true) ((4,1),false) (good_php_transport p5_03421 p4_2103 RUPResearch.KernelBase.u2149581322 a9135194152 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a9135194248 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135194248) ((3,3),true) ((4,1),false) (good_php_transport p5_02431 p4_3102 RUPResearch.KernelBase.u2149581322 a9135194248 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a9135194632 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135194632) ((3,3),true) ((4,1),false) (good_php_transport p5_14032 p4_0123 RUPResearch.KernelBase.u550293209602 a9135194632 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a9135196168 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135196168) ((3,3),true) ((4,1),false) (good_php_transport p5_01432 p4_1023 RUPResearch.KernelBase.u550293209602 a9135196168 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a9135202312 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135202312) ((3,3),true) ((4,1),false) (good_php_transport p5_13402 p4_2013 RUPResearch.KernelBase.u550293209602 a9135202312 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a9135226888 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135226888) ((3,3),true) ((4,1),false) (good_php_transport p5_12403 p4_3012 RUPResearch.KernelBase.u550293209602 a9135226888 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a9135325192 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135325192) ((3,3),true) ((4,1),false) (good_php_transport p5_24031 p4_0312 RUPResearch.KernelBase.u2149581322 a9135325192 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a9135718408 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135718408) ((3,3),true) ((4,1),false) (good_php_transport p5_20431 p4_1302 RUPResearch.KernelBase.u2149581322 a9135718408 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a9137291272 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9137291272) ((3,3),true) ((4,1),false) (good_php_transport p5_23401 p4_2301 RUPResearch.KernelBase.u2149581322 a9137291272 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a9135194120 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9135194120 a9168748552 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9168748552) ((3,3),true) ((4,1),false) (good_php_transport p5_34021 p4_0213 RUPResearch.KernelBase.u2149581322 a9168748552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a9269411848 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9269411848) ((3,3),true) ((4,1),false) (good_php_transport p5_30421 p4_1203 RUPResearch.KernelBase.u2149581322 a9269411848 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a9135194120 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9135194120 a45642416136 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45642416136) ((4,1),false) ((4,1),false) good45642416136 (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a9135194120 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9135194120 a43494932488 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43494932488) ((4,1),false) ((4,1),false) (good_php_transport p5_40321 p4_1023 RUPResearch.KernelBase.u2149581322 a43494932488 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a146574147592 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146574147592) ((3,3),true) ((4,1),false) (good_php_transport p5_43021 p4_2013 RUPResearch.KernelBase.u2149581322 a146574147592 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9135194120 a558891008008 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558891008008) ((3,3),true) ((4,1),false) (good_php_transport p5_42031 p4_3012 RUPResearch.KernelBase.u2149581322 a558891008008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a139586568200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586568202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586568232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586568328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586568712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586570248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586576392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,0),false),((3,3),false),((4,2),false)}

def a139586600968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,3),false),((4,2),false)}

def a139587092488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((3,3),false),((4,2),false)}

def a139588665352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((3,3),false),((4,2),false)}

def a139594956808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((3,3),false),((4,2),false)}

def a139620122632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,0),false),((3,3),false),((4,2),false)}

def a139720785928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,1),false),((3,3),false),((4,2),false)}

def a140123439112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((3,3),false),((4,2),false)}

def a148176502792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,3),false),((4,0),false),((4,2),false)}

def a173946306568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,3),false),((4,1),false),((4,2),false)}

def a689342382088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,3),false),((4,2),false),((4,3),false)}

theorem r35 : RobS (insert first (PHP 5 4)) 1 (↑a139586568200 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a139586568200 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a139586568200 a139586568202 (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586568202) ((2,3),true) ((3,2),true) (good_php_transport p5_02431 p4_0123 RUPResearch.KernelBase.u2149581322 a139586568202 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a139586568200 a139586568202 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586568202) ((2,3),true) ((3,2),true) (good_php_transport p5_02431 p4_0123 RUPResearch.KernelBase.u2149581322 a139586568202 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586568200 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586568200 a139586568232 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586568232) ((2,3),true) ((3,2),true) (good_php_transport p5_04231 p4_2103 RUPResearch.KernelBase.u2149581322 a139586568232 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586568328 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586568328) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_3102 RUPResearch.KernelBase.u2149581322 a139586568328 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586568712 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586568712) ((2,3),true) ((3,2),true) (good_php_transport p5_12043 p4_0123 RUPResearch.KernelBase.u550293209602 a139586568712 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586570248 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586570248) ((2,3),true) ((3,2),true) (good_php_transport p5_01243 p4_1023 RUPResearch.KernelBase.u550293209602 a139586570248 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586576392 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586576392) ((2,3),true) ((3,2),true) (good_php_transport p5_14203 p4_2013 RUPResearch.KernelBase.u550293209602 a139586576392 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586600968 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586600968) ((2,3),true) ((3,2),true) (good_php_transport p5_13204 p4_3012 RUPResearch.KernelBase.u550293209602 a139586600968 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586568200 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586568200 a139587092488 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139587092488) ((2,3),true) ((3,2),true) (good_php_transport p5_20431 p4_1023 RUPResearch.KernelBase.u2149581322 a139587092488 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139588665352 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139588665352) ((2,3),true) ((3,2),true) (good_php_transport p5_24031 p4_2013 RUPResearch.KernelBase.u2149581322 a139588665352 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139594956808 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139594956808) ((3,2),true) ((4,1),false) (good_php_transport p5_23041 p4_3012 RUPResearch.KernelBase.u2149581322 a139594956808 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139620122632 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139620122632) ((2,3),true) ((3,2),true) (good_php_transport p5_32041 p4_0312 RUPResearch.KernelBase.u2149581322 a139620122632 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139720785928 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139720785928) ((2,3),true) ((3,2),true) (good_php_transport p5_30241 p4_1302 RUPResearch.KernelBase.u2149581322 a139720785928 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a140123439112 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140123439112) ((2,3),true) ((4,1),false) (good_php_transport p5_34201 p4_2301 RUPResearch.KernelBase.u2149581322 a140123439112 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586568200 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586568200 a148176502792 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148176502792) ((2,3),true) ((3,2),true) (good_php_transport p5_42031 p4_0213 RUPResearch.KernelBase.u2149581322 a148176502792 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a173946306568 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a173946306568) ((4,1),false) ((4,1),false) (good_php_transport p5_40231 p4_1203 RUPResearch.KernelBase.u2149581322 a173946306568 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586568200 a139586568200 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586568200 a689342382088 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689342382088) ((2,3),true) ((3,2),true) (good_php_transport p5_43201 p4_3201 RUPResearch.KernelBase.u2149581322 a689342382088 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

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

theorem r36 : RobS (insert first (PHP 5 4)) 1 (↑a10739515400 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a10739515400 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10739515400 a10739515402 (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739515402) ((2,3),true) ((3,2),true) (good_php_transport p5_04231 p4_0123 RUPResearch.KernelBase.u2149581322 a10739515402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10739515400 a10739515402 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739515402) ((2,3),true) ((3,2),true) (good_php_transport p5_04231 p4_0123 RUPResearch.KernelBase.u2149581322 a10739515402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739515400 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10739515400 a10739515432 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739515432) ((2,3),true) ((3,2),true) (good_php_transport p5_02431 p4_2103 RUPResearch.KernelBase.u2149581322 a10739515432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739515528 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739515528) ((2,3),true) ((3,2),true) (good_php_transport p5_03421 p4_3102 RUPResearch.KernelBase.u2149581322 a10739515528 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739515912 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739515912) ((2,3),true) ((3,2),true) (good_php_transport p5_14023 p4_0123 RUPResearch.KernelBase.u550293209602 a10739515912 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739517448 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739517448) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_1023 RUPResearch.KernelBase.u550293209602 a10739517448 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739523592 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739523592) ((2,3),true) ((3,2),true) (good_php_transport p5_12403 p4_2013 RUPResearch.KernelBase.u550293209602 a10739523592 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739548168 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739548168) ((2,3),true) ((3,2),true) (good_php_transport p5_13402 p4_3012 RUPResearch.KernelBase.u550293209602 a10739548168 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739646472 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10739646472) ((2,3),true) ((3,2),true) (good_php_transport p5_24031 p4_0213 RUPResearch.KernelBase.u2149581322 a10739646472 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10740039688 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10740039688) ((2,3),true) ((3,2),true) (good_php_transport p5_20431 p4_1203 RUPResearch.KernelBase.u2149581322 a10740039688 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739515400 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10739515400 a10747904008 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10747904008) ((3,2),true) ((4,1),false) (good_php_transport p5_23401 p4_3201 RUPResearch.KernelBase.u2149581322 a10747904008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10773069832 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10773069832) ((2,3),true) ((3,2),true) (good_php_transport p5_34021 p4_0312 RUPResearch.KernelBase.u2149581322 a10773069832 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10873733128 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10873733128) ((2,3),true) ((3,2),true) (good_php_transport p5_30421 p4_1302 RUPResearch.KernelBase.u2149581322 a10873733128 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a11276386312 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11276386312) ((2,3),true) ((4,1),false) (good_php_transport p5_32401 p4_2301 RUPResearch.KernelBase.u2149581322 a11276386312 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a10739515400 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10739515400 a10739515400 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10739515400 a45099253768 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45099253768) ((4,1),false) ((4,1),false) (good_php_transport p5_40231 p4_1023 RUPResearch.KernelBase.u2149581322 a45099253768 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a148178468872 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148178468872) ((2,3),true) ((3,2),true) (good_php_transport p5_42031 p4_2013 RUPResearch.KernelBase.u2149581322 a148178468872 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10739515400 a560495329288 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560495329288) ((2,3),true) ((3,2),true) (good_php_transport p5_43021 p4_3012 RUPResearch.KernelBase.u2149581322 a560495329288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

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

theorem r37 : RobS (insert first (PHP 5 4)) 1 (↑a8732540960 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8732540960 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8732540960 a8732540962 (by decide +kernel) (good_php_insert_witness (C := first) (U := a8732540962) ((3,2),true) ((3,3),true) (good_php_transport p5_04321 p4_0213 RUPResearch.KernelBase.u2149581322 a8732540962 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8732540960 a8732540962 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8732540962) ((3,2),true) ((3,3),true) (good_php_transport p5_04321 p4_0213 RUPResearch.KernelBase.u2149581322 a8732540962 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a8732540968 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8732540968) ((3,2),true) ((3,3),true) (good_php_transport p5_03421 p4_1203 RUPResearch.KernelBase.u2149581322 a8732540968 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a8732540960 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8732540960 a8732541088 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8732541088) ((3,2),true) ((3,3),true) (good_php_transport p5_02431 p4_3201 RUPResearch.KernelBase.u2149581322 a8732541088 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a8732541472 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8732541472) ((3,2),true) ((3,3),true) (good_php_transport p5_14302 p4_0123 RUPResearch.KernelBase.u550293209602 a8732541472 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a8732543008 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8732543008) ((3,2),true) ((3,3),true) (good_php_transport p5_13402 p4_1023 RUPResearch.KernelBase.u550293209602 a8732543008 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a8732549152 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8732549152) ((3,2),true) ((3,3),true) (good_php_transport p5_01432 p4_2013 RUPResearch.KernelBase.u550293209602 a8732549152 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a8732573728 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8732573728) ((3,2),true) ((3,3),true) (good_php_transport p5_12430 p4_3012 RUPResearch.KernelBase.u550293209602 a8732573728 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a8732672032 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8732672032) ((3,2),true) ((3,3),true) (good_php_transport p5_24301 p4_0312 RUPResearch.KernelBase.u2149581322 a8732672032 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a8733065248 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8733065248) ((3,2),true) ((3,3),true) (good_php_transport p5_23401 p4_1302 RUPResearch.KernelBase.u2149581322 a8733065248 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a8734638112 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8734638112) ((3,2),true) ((3,3),true) (good_php_transport p5_20431 p4_2301 RUPResearch.KernelBase.u2149581322 a8734638112 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a8732540960 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8732540960 a8766095392 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8766095392) ((3,2),true) ((3,3),true) (good_php_transport p5_34021 p4_0123 RUPResearch.KernelBase.u2149581322 a8766095392 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a8732540960 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8732540960 a9269411872 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9269411872) ((3,3),true) ((4,1),false) (good_php_transport p5_30421 p4_2103 RUPResearch.KernelBase.u2149581322 a9269411872 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a10880024608 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10880024608) ((3,2),true) ((4,1),false) (good_php_transport p5_32401 p4_3102 RUPResearch.KernelBase.u2149581322 a10880024608 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a8732540960 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8732540960 a43092279328 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43092279328) ((4,1),false) ((4,1),false) (good_php_transport p5_43021 p4_1023 RUPResearch.KernelBase.u2149581322 a43092279328 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a146171494432 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146171494432) ((3,2),true) ((3,3),true) (good_php_transport p5_40321 p4_2013 RUPResearch.KernelBase.u2149581322 a146171494432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8732540960 a558488354848 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558488354848) ((3,2),true) ((3,3),true) (good_php_transport p5_42301 p4_3012 RUPResearch.KernelBase.u2149581322 a558488354848 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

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

theorem r38 : RobS (insert first (PHP 5 4)) 1 (↑a137581559810 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137581559810 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137581559810 a137581559818 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581559818) ((3,2),true) ((3,3),true) (good_php_transport p5_03421 p4_1023 RUPResearch.KernelBase.u2149581322 a137581559818 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137581559810 a137581559810 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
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
  · exact Or.inl (branch_weaken a137581559810 a137581559810 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137581559810 a137615114242 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137615114242) ((3,2),true) ((3,3),true) (good_php_transport p5_30421 p4_0123 RUPResearch.KernelBase.u2149581322 a137615114242 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a137581559810 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137581559810 a138118430722 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138118430722) ((3,3),true) ((4,1),false) (good_php_transport p5_34021 p4_2103 RUPResearch.KernelBase.u2149581322 a138118430722 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a139729043458 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139729043458) ((3,2),true) ((4,1),false) (good_php_transport p5_32041 p4_3102 RUPResearch.KernelBase.u2149581322 a139729043458 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a146171494402 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146171494402) ((3,2),true) ((3,3),true) (good_php_transport p5_40321 p4_0213 RUPResearch.KernelBase.u2149581322 a146171494402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a171941298178 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171941298178) ((4,1),false) ((4,1),false) (good_php_transport p5_43021 p4_1203 RUPResearch.KernelBase.u2149581322 a171941298178 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137581559810 a137581559810 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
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

theorem r39 : RobS (insert first (PHP 5 4)) 1 (↑a10737942560 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a10737942560 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10737942560 a10737942562 (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737942562) ((2,3),true) ((3,2),true) (good_php_transport p5_04231 p4_0213 RUPResearch.KernelBase.u2149581322 a10737942562 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10737942560 a10737942562 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737942562) ((2,3),true) ((3,2),true) (good_php_transport p5_04231 p4_0213 RUPResearch.KernelBase.u2149581322 a10737942562 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a10737942568 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737942568) ((2,3),true) ((3,2),true) (good_php_transport p5_02431 p4_1203 RUPResearch.KernelBase.u2149581322 a10737942568 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a10737942560 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737942560 a10737942688 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737942688) ((2,3),true) ((3,2),true) (good_php_transport p5_03421 p4_3201 RUPResearch.KernelBase.u2149581322 a10737942688 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a10737943072 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737943072) ((2,3),true) ((3,2),true) (good_php_transport p5_14203 p4_0123 RUPResearch.KernelBase.u550293209602 a10737943072 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a10737944608 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737944608) ((2,3),true) ((3,2),true) (good_php_transport p5_12403 p4_1023 RUPResearch.KernelBase.u550293209602 a10737944608 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a10737950752 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737950752) ((2,3),true) ((3,2),true) (good_php_transport p5_01423 p4_2013 RUPResearch.KernelBase.u550293209602 a10737950752 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a10737975328 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10737975328) ((2,3),true) ((3,2),true) (good_php_transport p5_13420 p4_3012 RUPResearch.KernelBase.u550293209602 a10737975328 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a10738073632 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10738073632) ((2,3),true) ((3,2),true) (good_php_transport p5_24031 p4_0123 RUPResearch.KernelBase.u2149581322 a10738073632 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a10737942560 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737942560 a10740039712 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10740039712) ((2,3),true) ((3,2),true) (good_php_transport p5_20431 p4_2103 RUPResearch.KernelBase.u2149581322 a10740039712 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a10746331168 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10746331168) ((3,2),true) ((4,1),false) (good_php_transport p5_23401 p4_3102 RUPResearch.KernelBase.u2149581322 a10746331168 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a10771496992 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771496992) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_0312 RUPResearch.KernelBase.u2149581322 a10771496992 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a10872160288 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10872160288) ((2,3),true) ((3,2),true) (good_php_transport p5_32401 p4_1302 RUPResearch.KernelBase.u2149581322 a10872160288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a11274813472 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11274813472) ((2,3),true) ((4,1),false) (good_php_transport p5_30421 p4_2301 RUPResearch.KernelBase.u2149581322 a11274813472 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a10737942560 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737942560 a10737942560 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10737942560 a45097680928 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45097680928) ((4,1),false) ((4,1),false) (good_php_transport p5_42031 p4_1023 RUPResearch.KernelBase.u2149581322 a45097680928 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a148176896032 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148176896032) ((2,3),true) ((3,2),true) (good_php_transport p5_40231 p4_2013 RUPResearch.KernelBase.u2149581322 a148176896032 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10737942560 a560493756448 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560493756448) ((2,3),true) ((3,2),true) (good_php_transport p5_43201 p4_3012 RUPResearch.KernelBase.u2149581322 a560493756448 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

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

theorem r40 : RobS (insert first (PHP 5 4)) 1 (↑a549789892640 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a549789892640 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549789892640 a549789892642 (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789892642) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_0213 RUPResearch.KernelBase.u2149581322 a549789892642 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549789892640 a549789892642 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789892642) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_0213 RUPResearch.KernelBase.u2149581322 a549789892642 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a549789892648 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789892648) ((2,3),true) ((3,2),true) (good_php_transport p5_02341 p4_1203 RUPResearch.KernelBase.u2149581322 a549789892648 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a549789892640 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789892640 a549789892768 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789892768) ((2,3),true) ((3,2),true) (good_php_transport p5_04321 p4_3201 RUPResearch.KernelBase.u2149581322 a549789892768 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a549789893152 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789893152) ((2,3),true) ((3,2),true) (good_php_transport p5_13204 p4_0123 RUPResearch.KernelBase.u550293209602 a549789893152 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a549789894688 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789894688) ((2,3),true) ((3,2),true) (good_php_transport p5_12304 p4_1023 RUPResearch.KernelBase.u550293209602 a549789894688 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a549789900832 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789900832) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_2013 RUPResearch.KernelBase.u550293209602 a549789900832 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a549789925408 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549789925408) ((2,3),true) ((3,2),true) (good_php_transport p5_14320 p4_3012 RUPResearch.KernelBase.u550293209602 a549789925408 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a549790023712 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549790023712) ((2,3),true) ((3,2),true) (good_php_transport p5_23041 p4_0123 RUPResearch.KernelBase.u2149581322 a549790023712 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a549789892640 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789892640 a549791989792 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791989792) ((2,3),true) ((3,2),true) (good_php_transport p5_20341 p4_2103 RUPResearch.KernelBase.u2149581322 a549791989792 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a549798281248 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549798281248) ((3,2),true) ((3,3),true) (good_php_transport p5_24301 p4_3102 RUPResearch.KernelBase.u2149581322 a549798281248 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a549789892640 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789892640 a549924110368 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549924110368) ((2,3),true) ((3,2),true) (good_php_transport p5_32041 p4_1023 RUPResearch.KernelBase.u2149581322 a549924110368 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a550326763552 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550326763552) ((2,3),true) ((3,3),true) (good_php_transport p5_30241 p4_2013 RUPResearch.KernelBase.u2149581322 a550326763552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a551937376288 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551937376288) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_3012 RUPResearch.KernelBase.u2149581322 a551937376288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a558379827232 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379827232) ((2,3),true) ((3,2),true) (good_php_transport p5_43201 p4_0312 RUPResearch.KernelBase.u2149581322 a558379827232 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a584149631008 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584149631008) ((4,1),false) ((4,1),false) (good_php_transport p5_42301 p4_1302 RUPResearch.KernelBase.u2149581322 a584149631008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a687228846112 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687228846112) ((2,3),true) ((3,2),true) (good_php_transport p5_40321 p4_2301 RUPResearch.KernelBase.u2149581322 a687228846112 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549789892640 a549789892640 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a550293209090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293209098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293209122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293209218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293209602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293211138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293217282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293241858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293340162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((3,2),false),((4,3),false)}

def a550295306242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false),((3,2),false),((4,3),false)}

def a550301597698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false),((3,2),false),((4,3),false)}

def a550326763522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,0),false),((3,2),false),((4,3),false)}

def a550427426818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,1),false),((3,2),false),((4,3),false)}

def a552440692738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false),((3,3),false),((4,3),false)}

def a558883143682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false),((4,0),false),((4,3),false)}

def a584652947458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false),((4,1),false),((4,3),false)}

def a687732162562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false),((4,2),false),((4,3),false)}

theorem r41 : RobS (insert first (PHP 5 4)) 1 (↑a550293209090 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a550293209090 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a550293209090 a550293209098 (by decide +kernel) (good_php_insert_witness (C := first) (U := a550293209098) ((2,3),true) ((3,3),true) (good_php_transport p5_02341 p4_1023 RUPResearch.KernelBase.u2149581322 a550293209098 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a550293209090 a550293209090 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550293209090 a550293209098 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550293209098) ((2,3),true) ((3,3),true) (good_php_transport p5_02341 p4_1023 RUPResearch.KernelBase.u2149581322 a550293209098 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a550293209122 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550293209122) ((2,3),true) ((3,3),true) (good_php_transport p5_03241 p4_2013 RUPResearch.KernelBase.u2149581322 a550293209122 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a550293209218 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550293209218) ((2,3),true) ((3,3),true) (good_php_transport p5_04231 p4_3012 RUPResearch.KernelBase.u2149581322 a550293209218 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a550293209602 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550293209602) ((2,3),true) ((3,3),true) RUPResearch.KernelBase.good550293209602 (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a550293211138 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550293211138) ((2,3),true) ((3,3),true) (good_php_transport p5_12034 p4_1023 RUPResearch.KernelBase.u550293209602 a550293211138 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a550293217282 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550293217282) ((2,3),true) ((3,3),true) (good_php_transport p5_13024 p4_2013 RUPResearch.KernelBase.u550293209602 a550293217282 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a550293241858 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550293241858) ((2,3),true) ((3,3),true) (good_php_transport p5_14023 p4_3012 RUPResearch.KernelBase.u550293209602 a550293241858 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a550293340162 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550293340162) ((2,3),true) ((3,3),true) (good_php_transport p5_20341 p4_0123 RUPResearch.KernelBase.u2149581322 a550293340162 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a550293209090 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550293209090 a550295306242 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550295306242) ((2,3),true) ((3,3),true) (good_php_transport p5_23041 p4_2103 RUPResearch.KernelBase.u2149581322 a550295306242 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a550301597698 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550301597698) ((3,3),true) ((4,1),false) (good_php_transport p5_24031 p4_3102 RUPResearch.KernelBase.u2149581322 a550301597698 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a550326763522 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550326763522) ((2,3),true) ((3,3),true) (good_php_transport p5_30241 p4_0213 RUPResearch.KernelBase.u2149581322 a550326763522 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a550427426818 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550427426818) ((2,3),true) ((3,3),true) (good_php_transport p5_32041 p4_1203 RUPResearch.KernelBase.u2149581322 a550427426818 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a550293209090 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550293209090 a552440692738 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552440692738) ((2,3),true) ((4,1),false) (good_php_transport p5_34021 p4_3201 RUPResearch.KernelBase.u2149581322 a552440692738 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a558883143682 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558883143682) ((2,3),true) ((3,3),true) (good_php_transport p5_40231 p4_0312 RUPResearch.KernelBase.u2149581322 a558883143682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a584652947458 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584652947458) ((4,1),false) ((4,1),false) (good_php_transport p5_42031 p4_1302 RUPResearch.KernelBase.u2149581322 a584652947458 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a687732162562 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687732162562) ((2,3),true) ((3,3),true) (good_php_transport p5_43021 p4_2301 RUPResearch.KernelBase.u2149581322 a687732162562 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a550293209090 a550293209090 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a139586961410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586961418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586961442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586961538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586961922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586963458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586969602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586994178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,3),false),((4,2),false)}

def a139587092482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((3,3),false),((4,2),false)}

def a139589058562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false),((3,3),false),((4,2),false)}

def a139595350018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false),((3,3),false),((4,2),false)}

def a139620515842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,0),false),((3,3),false),((4,2),false)}

def a139721179138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,1),false),((3,3),false),((4,2),false)}

def a140123832322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false),((3,3),false),((4,2),false)}

def a148176896002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false),((4,0),false),((4,2),false)}

def a173946699778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false),((4,1),false),((4,2),false)}

def a689342775298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,3),false),((4,2),false),((4,3),false)}

theorem r42 : RobS (insert first (PHP 5 4)) 1 (↑a139586961410 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a139586961410 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a139586961410 a139586961418 (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586961418) ((2,3),true) ((3,2),true) (good_php_transport p5_02431 p4_1023 RUPResearch.KernelBase.u2149581322 a139586961418 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a139586961410 a139586961410 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961410 a139586961418 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586961418) ((2,3),true) ((3,2),true) (good_php_transport p5_02431 p4_1023 RUPResearch.KernelBase.u2149581322 a139586961418 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586961442 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586961442) ((2,3),true) ((3,2),true) (good_php_transport p5_04231 p4_2013 RUPResearch.KernelBase.u2149581322 a139586961442 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586961538 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586961538) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_3012 RUPResearch.KernelBase.u2149581322 a139586961538 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586961922 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586961922) ((2,3),true) ((3,2),true) (good_php_transport p5_01243 p4_0123 RUPResearch.KernelBase.u550293209602 a139586961922 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586963458 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586963458) ((2,3),true) ((3,2),true) (good_php_transport p5_12043 p4_1023 RUPResearch.KernelBase.u550293209602 a139586963458 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586969602 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586969602) ((2,3),true) ((3,2),true) (good_php_transport p5_14023 p4_2013 RUPResearch.KernelBase.u550293209602 a139586969602 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586994178 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586994178) ((2,3),true) ((3,2),true) (good_php_transport p5_13024 p4_3012 RUPResearch.KernelBase.u550293209602 a139586994178 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139587092482 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139587092482) ((2,3),true) ((3,2),true) (good_php_transport p5_20431 p4_0123 RUPResearch.KernelBase.u2149581322 a139587092482 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586961410 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961410 a139589058562 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139589058562) ((2,3),true) ((3,2),true) (good_php_transport p5_24031 p4_2103 RUPResearch.KernelBase.u2149581322 a139589058562 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139595350018 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139595350018) ((3,2),true) ((4,1),false) (good_php_transport p5_23041 p4_3102 RUPResearch.KernelBase.u2149581322 a139595350018 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139620515842 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139620515842) ((2,3),true) ((3,2),true) (good_php_transport p5_30241 p4_0312 RUPResearch.KernelBase.u2149581322 a139620515842 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139721179138 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139721179138) ((2,3),true) ((3,2),true) (good_php_transport p5_32041 p4_1302 RUPResearch.KernelBase.u2149581322 a139721179138 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a140123832322 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140123832322) ((2,3),true) ((4,1),false) (good_php_transport p5_34021 p4_2301 RUPResearch.KernelBase.u2149581322 a140123832322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586961410 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961410 a148176896002 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148176896002) ((2,3),true) ((3,2),true) (good_php_transport p5_40231 p4_0213 RUPResearch.KernelBase.u2149581322 a148176896002 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a173946699778 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a173946699778) ((4,1),false) ((4,1),false) (good_php_transport p5_42031 p4_1203 RUPResearch.KernelBase.u2149581322 a173946699778 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a139586961410 a139586961410 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961410 a689342775298 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689342775298) ((2,3),true) ((3,2),true) (good_php_transport p5_43021 p4_3201 RUPResearch.KernelBase.u2149581322 a689342775298 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a549890162720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890162722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890162728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890162848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890163232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890164768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890170912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890195488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((3,1),false),((4,3),false)}

def a549890687008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false),((3,1),false),((4,3),false)}

def a549892259872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,2),false),((3,1),false),((4,3),false)}

def a549898551328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,3),false),((3,1),false),((4,3),false)}

def a549923717152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,0),false),((3,1),false),((4,3),false)}

def a550427033632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false),((3,2),false),((4,3),false)}

def a552037646368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false),((3,3),false),((4,3),false)}

def a558480097312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false),((4,0),false),((4,3),false)}

def a584249901088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false),((4,1),false),((4,3),false)}

def a687329116192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false),((4,2),false),((4,3),false)}

theorem r43 : RobS (insert first (PHP 5 4)) 1 (↑a549890162720 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a549890162720 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549890162720 a549890162722 (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890162722) ((2,3),true) ((3,2),true) (good_php_transport p5_02341 p4_0213 RUPResearch.KernelBase.u2149581322 a549890162722 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549890162720 a549890162722 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890162722) ((2,3),true) ((3,2),true) (good_php_transport p5_02341 p4_0213 RUPResearch.KernelBase.u2149581322 a549890162722 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a549890162728 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890162728) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_1203 RUPResearch.KernelBase.u2149581322 a549890162728 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a549890162720 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890162720 a549890162848 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890162848) ((2,3),true) ((3,2),true) (good_php_transport p5_04231 p4_3201 RUPResearch.KernelBase.u2149581322 a549890162848 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a549890163232 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890163232) ((2,3),true) ((3,2),true) (good_php_transport p5_12304 p4_0123 RUPResearch.KernelBase.u550293209602 a549890163232 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a549890164768 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890164768) ((2,3),true) ((3,2),true) (good_php_transport p5_13204 p4_1023 RUPResearch.KernelBase.u550293209602 a549890164768 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a549890170912 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890170912) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_2013 RUPResearch.KernelBase.u550293209602 a549890170912 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a549890195488 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890195488) ((2,3),true) ((3,2),true) (good_php_transport p5_14230 p4_3012 RUPResearch.KernelBase.u550293209602 a549890195488 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a549890162720 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890162720 a549890687008 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549890687008) ((2,3),true) ((3,2),true) (good_php_transport p5_23041 p4_1023 RUPResearch.KernelBase.u2149581322 a549890687008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a549892259872 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892259872) ((2,3),true) ((3,2),true) (good_php_transport p5_20341 p4_2013 RUPResearch.KernelBase.u2149581322 a549892259872 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a549898551328 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549898551328) ((3,2),true) ((3,3),true) (good_php_transport p5_24301 p4_3012 RUPResearch.KernelBase.u2149581322 a549898551328 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a549923717152 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549923717152) ((2,3),true) ((3,2),true) (good_php_transport p5_32041 p4_0123 RUPResearch.KernelBase.u2149581322 a549923717152 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a549890162720 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890162720 a550427033632 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550427033632) ((2,3),true) ((3,3),true) (good_php_transport p5_30241 p4_2103 RUPResearch.KernelBase.u2149581322 a550427033632 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a552037646368 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552037646368) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_3102 RUPResearch.KernelBase.u2149581322 a552037646368 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a558480097312 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558480097312) ((2,3),true) ((3,2),true) (good_php_transport p5_42301 p4_0312 RUPResearch.KernelBase.u2149581322 a558480097312 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a584249901088 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584249901088) ((4,1),false) ((4,1),false) (good_php_transport p5_43201 p4_1302 RUPResearch.KernelBase.u2149581322 a584249901088 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a687329116192 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687329116192) ((2,3),true) ((3,2),true) (good_php_transport p5_40231 p4_2301 RUPResearch.KernelBase.u2149581322 a687329116192 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549890162720 a549890162720 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549892128770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892128778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892128802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892128898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892129282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892130818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892136962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892161538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892259842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,2),false),((3,1),false),((4,3),false)}

def a549892653058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false),((3,1),false),((4,3),false)}

def a549900517378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((2,3),false),((3,1),false),((4,3),false)}

def a549925683202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,0),false),((3,1),false),((4,3),false)}

def a550428999682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false),((3,2),false),((4,3),false)}

def a552039612418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false),((3,3),false),((4,3),false)}

def a558482063362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false),((4,0),false),((4,3),false)}

def a584251867138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false),((4,1),false),((4,3),false)}

def a687331082242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false),((4,2),false),((4,3),false)}

theorem r44 : RobS (insert first (PHP 5 4)) 1 (↑a549892128770 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a549892128770 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549892128770 a549892128778 (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892128778) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_1023 RUPResearch.KernelBase.u2149581322 a549892128778 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549892128770 a549892128770 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549892128770 a549892128778 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892128778) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_1023 RUPResearch.KernelBase.u2149581322 a549892128778 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a549892128802 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892128802) ((2,3),true) ((3,2),true) (good_php_transport p5_02341 p4_2013 RUPResearch.KernelBase.u2149581322 a549892128802 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a549892128898 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892128898) ((2,3),true) ((3,2),true) (good_php_transport p5_04321 p4_3012 RUPResearch.KernelBase.u2149581322 a549892128898 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a549892129282 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892129282) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u550293209602 a549892129282 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a549892130818 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892130818) ((2,3),true) ((3,2),true) (good_php_transport p5_13024 p4_1023 RUPResearch.KernelBase.u550293209602 a549892130818 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a549892136962 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892136962) ((2,3),true) ((3,2),true) (good_php_transport p5_12034 p4_2013 RUPResearch.KernelBase.u550293209602 a549892136962 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a549892161538 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892161538) ((2,3),true) ((3,2),true) (good_php_transport p5_14032 p4_3012 RUPResearch.KernelBase.u550293209602 a549892161538 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a549892259842 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892259842) ((2,3),true) ((3,2),true) (good_php_transport p5_20341 p4_0213 RUPResearch.KernelBase.u2149581322 a549892259842 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a549892653058 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892653058) ((2,3),true) ((3,2),true) (good_php_transport p5_23041 p4_1203 RUPResearch.KernelBase.u2149581322 a549892653058 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a549892128770 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549892128770 a549900517378 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549900517378) ((3,2),true) ((3,3),true) (good_php_transport p5_24031 p4_3201 RUPResearch.KernelBase.u2149581322 a549900517378 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a549925683202 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549925683202) ((2,3),true) ((3,2),true) (good_php_transport p5_30241 p4_0123 RUPResearch.KernelBase.u2149581322 a549925683202 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a549892128770 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549892128770 a550428999682 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550428999682) ((2,3),true) ((3,3),true) (good_php_transport p5_32041 p4_2103 RUPResearch.KernelBase.u2149581322 a550428999682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a552039612418 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552039612418) ((2,3),true) ((3,2),true) (good_php_transport p5_34021 p4_3102 RUPResearch.KernelBase.u2149581322 a552039612418 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a558482063362 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558482063362) ((2,3),true) ((3,2),true) (good_php_transport p5_40321 p4_0312 RUPResearch.KernelBase.u2149581322 a558482063362 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a584251867138 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584251867138) ((4,1),false) ((4,1),false) (good_php_transport p5_43021 p4_1302 RUPResearch.KernelBase.u2149581322 a584251867138 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a687331082242 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687331082242) ((2,3),true) ((3,2),true) (good_php_transport p5_42031 p4_2301 RUPResearch.KernelBase.u2149581322 a687331082242 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549892128770 a549892128770 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a8724185120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,1),false),((4,0),false)}

def a8724185122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((3,1),false),((4,0),false)}

def a8724185128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((3,1),false),((4,0),false)}

def a8724185248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((3,1),false),((4,0),false)}

def a8724185632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,3),false),((3,1),false),((4,0),false)}

def a8724187168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,3),false),((3,1),false),((4,0),false)}

def a8724193312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((3,1),false),((4,0),false)}

def a8724316192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,0),false),((3,1),false),((4,0),false)}

def a8724709408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,1),false),((3,1),false),((4,0),false)}

def a8726282272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((2,2),false),((3,1),false),((4,0),false)}

def a8757739552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a9261056032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,1),false),((3,2),false),((4,0),false)}

def a10871668768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,1),false),((3,3),false),((4,0),false)}

def a43083923488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,1),false),((4,0),false),((4,1),false)}

def a146163138592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,1),false),((4,0),false),((4,2),false)}

def a558479999008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,1),false),((4,0),false),((4,3),false)}

theorem r45 : RobS (insert first (PHP 5 4)) 1 (↑a8724185120 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8724185120 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8724185120 a8724185122 (by decide +kernel) (good_php_insert_witness (C := first) (U := a8724185122) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_0213 RUPResearch.KernelBase.u2149581322 a8724185122 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8724185120 a8724185122 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8724185122) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_0213 RUPResearch.KernelBase.u2149581322 a8724185122 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a8724185128 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8724185128) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_1203 RUPResearch.KernelBase.u2149581322 a8724185128 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a8724185120 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8724185120 a8724185248 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8724185248) ((2,3),true) ((3,2),true) (good_php_transport p5_01432 p4_3201 RUPResearch.KernelBase.u2149581322 a8724185248 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a8724185632 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8724185632) ((2,3),true) ((3,2),true) (good_php_transport p5_14302 p4_0312 RUPResearch.KernelBase.u2149581322 a8724185632 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a8724187168 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8724187168) ((2,3),true) ((3,2),true) (good_php_transport p5_13402 p4_1302 RUPResearch.KernelBase.u2149581322 a8724187168 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a8724193312 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8724193312) ((2,3),true) ((3,2),true) (good_php_transport p5_10432 p4_2301 RUPResearch.KernelBase.u2149581322 a8724193312 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a8724185120 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8724185120 a8724316192 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8724316192) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_0123 RUPResearch.KernelBase.u550293209602 a8724316192 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a8724709408 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8724709408) ((2,3),true) ((3,2),true) (good_php_transport p5_23401 p4_1023 RUPResearch.KernelBase.u550293209602 a8724709408 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a8726282272 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8726282272) ((2,3),true) ((3,2),true) (good_php_transport p5_02431 p4_2013 RUPResearch.KernelBase.u550293209602 a8726282272 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a8732573728 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8732573728) ((3,2),true) ((3,3),true) (good_php_transport p5_12430 p4_3012 RUPResearch.KernelBase.u550293209602 a8732573728 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a8757739552 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757739552) ((2,3),true) ((3,2),true) (good_php_transport p5_34012 p4_0123 RUPResearch.KernelBase.u2149581322 a8757739552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a8724185120 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8724185120 a9261056032 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9261056032) ((2,3),true) ((3,3),true) (good_php_transport p5_30412 p4_2103 RUPResearch.KernelBase.u2149581322 a9261056032 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a10871668768 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10871668768) ((2,3),true) ((3,2),true) (good_php_transport p5_31402 p4_3102 RUPResearch.KernelBase.u2149581322 a10871668768 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a8724185120 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8724185120 a43083923488 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43083923488) ((4,1),false) ((4,1),false) (good_php_transport p5_43012 p4_1023 RUPResearch.KernelBase.u2149581322 a43083923488 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a146163138592 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146163138592) ((2,3),true) ((3,2),true) (good_php_transport p5_40312 p4_2013 RUPResearch.KernelBase.u2149581322 a146163138592 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8724185120 a558479999008 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558479999008) ((2,3),true) ((3,2),true) (good_php_transport p5_41302 p4_3012 RUPResearch.KernelBase.u2149581322 a558479999008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a137472540680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((4,2),false)}

def a137472540682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((3,0),false),((4,2),false)}

def a137472540712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((3,0),false),((4,2),false)}

def a137472540808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((3,0),false),((4,2),false)}

def a137472541192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((3,0),false),((4,2),false)}

def a137472542728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((3,0),false),((4,2),false)}

def a137472548872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((3,0),false),((4,2),false)}

def a137472671752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,0),false),((4,2),false)}

def a137473064968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false),((3,0),false),((4,2),false)}

def a137474637832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,0),false),((4,2),false)}

def a137606758408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((3,1),false),((4,2),false)}

def a138009411592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a139620024328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((3,3),false),((4,2),false)}

def a146062475272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a171832279048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((4,1),false),((4,2),false)}

def a687228354568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((4,2),false),((4,3),false)}

theorem r46 : RobS (insert first (PHP 5 4)) 1 (↑a137472540680 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137472540680 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137472540680 a137472540682 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137472540682) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u2149581322 a137472540682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137472540680 a137472540682 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137472540682) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u2149581322 a137472540682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137472540680 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472540680 a137472540712 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137472540712) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_2103 RUPResearch.KernelBase.u2149581322 a137472540712 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137472540808 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137472540808) ((2,3),true) ((3,2),true) (good_php_transport p5_01342 p4_3102 RUPResearch.KernelBase.u2149581322 a137472540808 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137472541192 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137472541192) ((2,3),true) ((3,2),true) (good_php_transport p5_13042 p4_0312 RUPResearch.KernelBase.u2149581322 a137472541192 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137472542728 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137472542728) ((2,3),true) ((3,2),true) (good_php_transport p5_10342 p4_1302 RUPResearch.KernelBase.u2149581322 a137472542728 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137472548872 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137472548872) ((2,3),true) ((3,2),true) (good_php_transport p5_14302 p4_2301 RUPResearch.KernelBase.u2149581322 a137472548872 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137472540680 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472540680 a137472671752 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137472671752) ((2,3),true) ((3,2),true) (good_php_transport p5_23041 p4_0123 RUPResearch.KernelBase.u550293209602 a137472671752 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137473064968 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473064968) ((2,3),true) ((3,2),true) (good_php_transport p5_02341 p4_1023 RUPResearch.KernelBase.u550293209602 a137473064968 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137474637832 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137474637832) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_2013 RUPResearch.KernelBase.u550293209602 a137474637832 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137480929288 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480929288) ((3,2),true) ((3,3),true) (good_php_transport p5_12304 p4_3012 RUPResearch.KernelBase.u550293209602 a137480929288 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137472540680 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472540680 a137606758408 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137606758408) ((2,3),true) ((3,2),true) (good_php_transport p5_30412 p4_1023 RUPResearch.KernelBase.u2149581322 a137606758408 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a138009411592 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138009411592) ((2,3),true) ((3,3),true) (good_php_transport p5_34012 p4_2013 RUPResearch.KernelBase.u2149581322 a138009411592 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a139620024328 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139620024328) ((2,3),true) ((3,2),true) (good_php_transport p5_31042 p4_3012 RUPResearch.KernelBase.u2149581322 a139620024328 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a146062475272 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146062475272) ((2,3),true) ((3,2),true) (good_php_transport p5_43012 p4_0213 RUPResearch.KernelBase.u2149581322 a146062475272 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a171832279048 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171832279048) ((4,1),false) ((4,1),false) (good_php_transport p5_40312 p4_1203 RUPResearch.KernelBase.u2149581322 a171832279048 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137472540680 a137472540680 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472540680 a687228354568 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687228354568) ((2,3),true) ((3,2),true) (good_php_transport p5_41302 p4_3201 RUPResearch.KernelBase.u2149581322 a687228354568 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a9126838280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,2),false),((4,0),false)}

def a9126838282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((3,2),false),((4,0),false)}

def a9126838312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((3,2),false),((4,0),false)}

def a9126838408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((3,2),false),((4,0),false)}

def a9126838792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((3,2),false),((4,0),false)}

def a9126840328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((3,2),false),((4,0),false)}

def a9126846472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((3,2),false),((4,0),false)}

def a9126969352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,2),false),((4,0),false)}

def a9127362568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,1),false),((3,2),false),((4,0),false)}

def a9128935432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,2),false),((4,0),false)}

def a9160392712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,0),false),((3,2),false),((4,0),false)}

def a9261056008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,1),false),((3,2),false),((4,0),false)}

def a11274321928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,2),false),((3,3),false),((4,0),false)}

def a43486576648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,2),false),((4,0),false),((4,1),false)}

def a146565791752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,2),false),((4,0),false),((4,2),false)}

def a558882652168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,2),false),((4,0),false),((4,3),false)}

theorem r47 : RobS (insert first (PHP 5 4)) 1 (↑a9126838280 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a9126838280 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a9126838280 a9126838282 (by decide +kernel) (good_php_insert_witness (C := first) (U := a9126838282) ((2,3),true) ((3,3),true) (good_php_transport p5_04312 p4_0123 RUPResearch.KernelBase.u2149581322 a9126838282 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a9126838280 a9126838282 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9126838282) ((2,3),true) ((3,3),true) (good_php_transport p5_04312 p4_0123 RUPResearch.KernelBase.u2149581322 a9126838282 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a9126838280 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9126838280 a9126838312 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9126838312) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_2103 RUPResearch.KernelBase.u2149581322 a9126838312 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a9126838408 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9126838408) ((2,3),true) ((3,3),true) (good_php_transport p5_01432 p4_3102 RUPResearch.KernelBase.u2149581322 a9126838408 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a9126838792 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9126838792) ((2,3),true) ((3,3),true) (good_php_transport p5_14032 p4_0312 RUPResearch.KernelBase.u2149581322 a9126838792 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a9126840328 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9126840328) ((2,3),true) ((3,3),true) (good_php_transport p5_10432 p4_1302 RUPResearch.KernelBase.u2149581322 a9126840328 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a9126846472 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9126846472) ((2,3),true) ((3,3),true) (good_php_transport p5_13402 p4_2301 RUPResearch.KernelBase.u2149581322 a9126846472 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a9126838280 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9126838280 a9126969352 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9126969352) ((2,3),true) ((3,3),true) (good_php_transport p5_24031 p4_0123 RUPResearch.KernelBase.u550293209602 a9126969352 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a9127362568 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9127362568) ((2,3),true) ((3,3),true) (good_php_transport p5_02431 p4_1023 RUPResearch.KernelBase.u550293209602 a9127362568 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a9128935432 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9128935432) ((2,3),true) ((3,3),true) (good_php_transport p5_23401 p4_2013 RUPResearch.KernelBase.u550293209602 a9128935432 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a9135226888 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135226888) ((3,3),true) ((4,1),false) (good_php_transport p5_12403 p4_3012 RUPResearch.KernelBase.u550293209602 a9135226888 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a9160392712 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9160392712) ((2,3),true) ((3,3),true) (good_php_transport p5_34012 p4_0213 RUPResearch.KernelBase.u2149581322 a9160392712 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a9261056008 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9261056008) ((2,3),true) ((3,3),true) (good_php_transport p5_30412 p4_1203 RUPResearch.KernelBase.u2149581322 a9261056008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a9126838280 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9126838280 a11274321928 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11274321928) ((2,3),true) ((4,1),false) (good_php_transport p5_31402 p4_3201 RUPResearch.KernelBase.u2149581322 a11274321928 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a9126838280 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9126838280 a43486576648 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43486576648) ((4,1),false) ((4,1),false) (good_php_transport p5_40312 p4_1023 RUPResearch.KernelBase.u2149581322 a43486576648 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a146565791752 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146565791752) ((2,3),true) ((3,3),true) (good_php_transport p5_43012 p4_2013 RUPResearch.KernelBase.u2149581322 a146565791752 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9126838280 a558882652168 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558882652168) ((2,3),true) ((3,3),true) (good_php_transport p5_41032 p4_3012 RUPResearch.KernelBase.u2149581322 a558882652168 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

#print axioms r47

end RUPResearch.KernelDominance7
