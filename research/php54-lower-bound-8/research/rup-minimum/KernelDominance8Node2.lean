import KernelDominance8Node1

namespace RUPResearch.KernelDominance8

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a549757913090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,3),false)}

def a549757913098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,2),false),((4,3),false)}

def a549757913122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((2,2),false),((4,3),false)}

def a549757913218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((2,2),false),((4,3),false)}

def a549757913602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,2),false),((4,3),false)}

def a549757921282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((2,2),false),((4,3),false)}

def a549757945858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,2),false),((4,3),false)}

def a549758044162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((2,2),false),((4,3),false)}

def a549758437378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((2,2),false),((4,3),false)}

def a549766301698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((2,3),false),((4,3),false)}

def a549791467522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,0),false),((4,3),false)}

def a549892130818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,1),false),((4,3),false)}

def a550294784002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((3,2),false),((4,3),false)}

def a558347847682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,0),false),((4,3),false)}

def a584117651458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,1),false),((4,3),false)}

def a687196866562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((4,2),false),((4,3),false)}

theorem r32 : RobS (insert first (PHP 5 4)) 1 (↑a549757913090 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a549757913090 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549757913090 a549757913098 (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757913098) ((2,3),true) ((3,2),false) (good_php_transport p5_01243 p4_1023 RUPResearch.KernelBase.u2149581322 a549757913098 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549757913090 a549757913090 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549757913090 a549757913098 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757913098) ((2,3),true) ((3,2),false) (good_php_transport p5_01243 p4_1023 RUPResearch.KernelBase.u2149581322 a549757913098 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757913122 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757913122) ((2,3),true) ((3,2),false) (good_php_transport p5_02143 p4_2013 RUPResearch.KernelBase.u2149581322 a549757913122 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757913218 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757913218) ((2,3),true) ((3,2),false) (good_php_transport p5_04123 p4_3012 RUPResearch.KernelBase.u2149581322 a549757913218 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757913602 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757913602) ((2,3),true) ((3,2),false) (good_php_transport p5_10243 p4_0123 RUPResearch.KernelBase.u2149581322 a549757913602 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757913090 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549757913090 a549757921282 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757921282) ((2,3),true) ((3,2),false) (good_php_transport p5_12043 p4_2103 RUPResearch.KernelBase.u2149581322 a549757921282 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757945858 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549757945858) ((2,3),true) ((3,2),false) (good_php_transport p5_14023 p4_3102 RUPResearch.KernelBase.u2149581322 a549757945858 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549758044162 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549758044162) ((2,3),true) ((3,2),false) (good_php_transport p5_20143 p4_0213 RUPResearch.KernelBase.u2149581322 a549758044162 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549758437378 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549758437378) ((2,3),true) ((3,2),false) (good_php_transport p5_21043 p4_1203 RUPResearch.KernelBase.u2149581322 a549758437378 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757913090 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549757913090 a549766301698 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549766301698) ((3,2),false) ((4,1),false) (good_php_transport p5_24013 p4_3201 RUPResearch.KernelBase.u2149581322 a549766301698 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549791467522 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791467522) ((2,3),true) ((3,2),false) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u550293209602 a549791467522 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549892130818 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549892130818) ((2,3),true) ((3,2),false) (good_php_transport p5_13024 p4_1023 RUPResearch.KernelBase.u550293209602 a549892130818 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a550294784002 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550294784002) ((3,2),false) ((3,2),false) (good_php_transport p5_23014 p4_2013 RUPResearch.KernelBase.u550293209602 a550294784002 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a551905396738 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551905396738) ((2,3),true) ((3,2),false) (good_php_transport p5_34012 p4_3012 RUPResearch.KernelBase.u550293209602 a551905396738 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a558347847682 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558347847682) ((2,3),true) ((3,2),false) (good_php_transport p5_40123 p4_0312 RUPResearch.KernelBase.u2149581322 a558347847682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a584117651458 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584117651458) ((4,1),false) ((4,1),false) (good_php_transport p5_41023 p4_1302 RUPResearch.KernelBase.u2149581322 a584117651458 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a687196866562 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687196866562) ((2,3),true) ((3,2),false) (good_php_transport p5_42013 p4_2301 RUPResearch.KernelBase.u2149581322 a687196866562 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549757913090 a549757913090 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137439117320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((4,2),false)}

def a137439117322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,0),false),((4,2),false)}

def a137439117352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,0),false),((4,2),false)}

def a137439117448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,0),false),((4,2),false)}

def a137439117832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,3),false),((2,0),false),((4,2),false)}

def a137439119368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,0),false),((4,2),false)}

def a137439125512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((1,3),false),((2,0),false),((4,2),false)}

def a137439641608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,1),false),((4,2),false)}

def a137441214472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,2),false),((4,2),false)}

def a137447505928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((2,3),false),((4,2),false)}

def a137573335048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,1),false),((4,2),false)}

def a137975988232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((3,2),false),((4,2),false)}

def a146029051912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((4,0),false),((4,2),false)}

def a171798855688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((4,1),false),((4,2),false)}

def a687194931208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,0),false),((4,2),false),((4,3),false)}

theorem r33 : RobS (insert first (PHP 5 4)) 1 (↑a137439117320 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137439117320 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137439117320 a137439117322 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439117322) ((2,3),true) ((3,2),false) (good_php_transport p5_02413 p4_0123 RUPResearch.KernelBase.u2149581322 a137439117322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137439117320 a137439117322 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439117322) ((2,3),true) ((3,2),false) (good_php_transport p5_02413 p4_0123 RUPResearch.KernelBase.u2149581322 a137439117322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137439117320 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439117320 a137439117352 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439117352) ((2,3),true) ((3,2),false) (good_php_transport p5_04213 p4_2103 RUPResearch.KernelBase.u2149581322 a137439117352 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137439117448 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439117448) ((2,3),true) ((3,2),false) (good_php_transport p5_01243 p4_3102 RUPResearch.KernelBase.u2149581322 a137439117448 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137439117832 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439117832) ((2,3),true) ((3,2),false) (good_php_transport p5_12043 p4_0312 RUPResearch.KernelBase.u2149581322 a137439117832 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137439119368 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439119368) ((2,3),true) ((3,2),false) (good_php_transport p5_10243 p4_1302 RUPResearch.KernelBase.u2149581322 a137439119368 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137439125512 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439125512) ((2,3),true) ((3,2),false) (good_php_transport p5_14203 p4_2301 RUPResearch.KernelBase.u2149581322 a137439125512 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137439117320 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439117320 a137439117320 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439117320 a137439641608 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439641608) ((2,3),true) ((3,2),false) (good_php_transport p5_20413 p4_1023 RUPResearch.KernelBase.u2149581322 a137439641608 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137441214472 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137441214472) ((2,3),true) ((3,2),false) (good_php_transport p5_24013 p4_2013 RUPResearch.KernelBase.u2149581322 a137441214472 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137447505928 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447505928) ((3,2),false) ((4,1),false) (good_php_transport p5_21043 p4_3012 RUPResearch.KernelBase.u2149581322 a137447505928 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137472671752 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137472671752) ((2,3),true) ((3,2),false) (good_php_transport p5_23041 p4_0123 RUPResearch.KernelBase.u550293209602 a137472671752 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137573335048 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573335048) ((2,3),true) ((3,2),false) (good_php_transport p5_03241 p4_1023 RUPResearch.KernelBase.u550293209602 a137573335048 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137975988232 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137975988232) ((3,2),false) ((3,2),false) (good_php_transport p5_34201 p4_2013 RUPResearch.KernelBase.u550293209602 a137975988232 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a139586600968 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586600968) ((2,3),true) ((3,2),false) (good_php_transport p5_13204 p4_3012 RUPResearch.KernelBase.u550293209602 a139586600968 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a146029051912 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146029051912) ((2,3),true) ((3,2),false) (good_php_transport p5_42013 p4_0213 RUPResearch.KernelBase.u2149581322 a146029051912 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a171798855688 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171798855688) ((4,1),false) ((4,1),false) (good_php_transport p5_40213 p4_1203 RUPResearch.KernelBase.u2149581322 a171798855688 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439117320 a137439117320 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439117320 a687194931208 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687194931208) ((2,3),true) ((3,2),false) (good_php_transport p5_41203 p4_3201 RUPResearch.KernelBase.u2149581322 a687194931208 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a137447344130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,2),false)}

def a137447344138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,3),false),((4,2),false)}

def a137447344162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((2,3),false),((4,2),false)}

def a137447344258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((2,3),false),((4,2),false)}

def a137447344642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,3),false),((4,2),false)}

def a137447352322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,2),false),((2,3),false),((4,2),false)}

def a137447376898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,3),false),((4,2),false)}

def a137447475202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,0),false),((2,3),false),((4,2),false)}

def a137447868418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,1),false),((2,3),false),((4,2),false)}

def a137449441282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,2),false),((2,3),false),((4,2),false)}

def a137480898562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,0),false),((4,2),false)}

def a137984215042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,2),false),((4,2),false)}

def a146037278722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,0),false),((4,2),false)}

def a171807082498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,1),false),((4,2),false)}

def a687203158018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((4,2),false),((4,3),false)}

theorem r34 : RobS (insert first (PHP 5 4)) 1 (↑a137447344130 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137447344130 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137447344130 a137447344138 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447344138) ((3,2),false) ((4,1),false) (good_php_transport p5_01423 p4_1023 RUPResearch.KernelBase.u2149581322 a137447344138 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137447344130 a137447344130 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447344130 a137447344138 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447344138) ((3,2),false) ((4,1),false) (good_php_transport p5_01423 p4_1023 RUPResearch.KernelBase.u2149581322 a137447344138 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447344162 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447344162) ((3,2),false) ((4,1),false) (good_php_transport p5_04123 p4_2013 RUPResearch.KernelBase.u2149581322 a137447344162 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447344258 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447344258) ((3,2),false) ((4,1),false) (good_php_transport p5_02143 p4_3012 RUPResearch.KernelBase.u2149581322 a137447344258 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447344642 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447344642) ((3,2),false) ((4,1),false) (good_php_transport p5_10423 p4_0123 RUPResearch.KernelBase.u2149581322 a137447344642 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447344130 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447344130 a137447352322 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447352322) ((3,2),false) ((4,1),false) (good_php_transport p5_14023 p4_2103 RUPResearch.KernelBase.u2149581322 a137447352322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447376898 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447376898) ((3,2),false) ((4,1),false) (good_php_transport p5_12043 p4_3102 RUPResearch.KernelBase.u2149581322 a137447376898 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447475202 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447475202) ((3,2),false) ((4,1),false) (good_php_transport p5_20143 p4_0312 RUPResearch.KernelBase.u2149581322 a137447475202 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447868418 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447868418) ((3,2),false) ((4,1),false) (good_php_transport p5_21043 p4_1302 RUPResearch.KernelBase.u2149581322 a137447868418 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137449441282 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137449441282) ((3,2),false) ((4,1),false) (good_php_transport p5_24013 p4_2301 RUPResearch.KernelBase.u2149581322 a137449441282 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447344130 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447344130 a137480898562 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137480898562) ((3,2),false) ((4,1),false) (good_php_transport p5_03142 p4_0123 RUPResearch.KernelBase.u550293209602 a137480898562 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137581561858 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581561858) ((3,2),false) ((4,1),false) (good_php_transport p5_13042 p4_1023 RUPResearch.KernelBase.u550293209602 a137581561858 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137984215042 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137984215042) ((3,2),false) ((3,2),false) (good_php_transport p5_34012 p4_2013 RUPResearch.KernelBase.u550293209602 a137984215042 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a139594827778 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139594827778) ((3,2),false) ((4,1),false) (good_php_transport p5_23014 p4_3012 RUPResearch.KernelBase.u550293209602 a139594827778 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a146037278722 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146037278722) ((3,2),false) ((4,1),false) (good_php_transport p5_40123 p4_0213 RUPResearch.KernelBase.u2149581322 a146037278722 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a171807082498 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171807082498) ((4,1),false) ((4,1),false) (good_php_transport p5_41023 p4_1203 RUPResearch.KernelBase.u2149581322 a171807082498 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137447344130 a137447344130 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137447344130 a687203158018 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687203158018) ((3,2),false) ((4,1),false) (good_php_transport p5_42013 p4_3201 RUPResearch.KernelBase.u2149581322 a687203158018 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a137439510530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((4,2),false)}

def a137439510538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,1),false),((4,2),false)}

def a137439510562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((2,1),false),((4,2),false)}

def a137439510658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,1),false),((4,2),false)}

def a137439511042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,1),false),((4,2),false)}

def a137439512578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((1,3),false),((2,1),false),((4,2),false)}

def a137439518722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((1,3),false),((2,1),false),((4,2),false)}

def a137439641602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,0),false),((2,1),false),((4,2),false)}

def a137441607682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((2,2),false),((4,2),false)}

def a137447899138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((2,3),false),((4,2),false)}

def a137473064962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,0),false),((4,2),false)}

def a137976381442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((3,2),false),((4,2),false)}

def a146029445122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((4,0),false),((4,2),false)}

def a171799248898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((4,1),false),((4,2),false)}

def a687195324418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((2,1),false),((4,2),false),((4,3),false)}

theorem r35 : RobS (insert first (PHP 5 4)) 1 (↑a137439510530 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137439510530 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137439510530 a137439510538 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439510538) ((2,3),true) ((3,2),false) (good_php_transport p5_02413 p4_1023 RUPResearch.KernelBase.u2149581322 a137439510538 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137439510530 a137439510530 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439510530 a137439510538 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439510538) ((2,3),true) ((3,2),false) (good_php_transport p5_02413 p4_1023 RUPResearch.KernelBase.u2149581322 a137439510538 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137439510562 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439510562) ((2,3),true) ((3,2),false) (good_php_transport p5_04213 p4_2013 RUPResearch.KernelBase.u2149581322 a137439510562 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137439510658 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439510658) ((2,3),true) ((3,2),false) (good_php_transport p5_01243 p4_3012 RUPResearch.KernelBase.u2149581322 a137439510658 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137439511042 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439511042) ((2,3),true) ((3,2),false) (good_php_transport p5_10243 p4_0312 RUPResearch.KernelBase.u2149581322 a137439511042 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137439512578 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439512578) ((2,3),true) ((3,2),false) (good_php_transport p5_12043 p4_1302 RUPResearch.KernelBase.u2149581322 a137439512578 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137439518722 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439518722) ((2,3),true) ((3,2),false) (good_php_transport p5_14023 p4_2301 RUPResearch.KernelBase.u2149581322 a137439518722 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137439510530 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439510530 a137439641602 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439641602) ((2,3),true) ((3,2),false) (good_php_transport p5_20413 p4_0123 RUPResearch.KernelBase.u2149581322 a137439641602 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137439510530 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439510530 a137441607682 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137441607682) ((2,3),true) ((3,2),false) (good_php_transport p5_24013 p4_2103 RUPResearch.KernelBase.u2149581322 a137441607682 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137447899138 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447899138) ((3,2),false) ((4,1),false) (good_php_transport p5_21043 p4_3102 RUPResearch.KernelBase.u2149581322 a137447899138 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137473064962 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473064962) ((2,3),true) ((3,2),false) (good_php_transport p5_03241 p4_0123 RUPResearch.KernelBase.u550293209602 a137473064962 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137573728258 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573728258) ((2,3),true) ((3,2),false) (good_php_transport p5_23041 p4_1023 RUPResearch.KernelBase.u550293209602 a137573728258 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137976381442 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137976381442) ((3,2),false) ((3,2),false) (good_php_transport p5_34021 p4_2013 RUPResearch.KernelBase.u550293209602 a137976381442 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a139586994178 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139586994178) ((2,3),true) ((3,2),false) (good_php_transport p5_13024 p4_3012 RUPResearch.KernelBase.u550293209602 a139586994178 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a146029445122 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146029445122) ((2,3),true) ((3,2),false) (good_php_transport p5_40213 p4_0213 RUPResearch.KernelBase.u2149581322 a146029445122 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a171799248898 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171799248898) ((4,1),false) ((4,1),false) (good_php_transport p5_42013 p4_1203 RUPResearch.KernelBase.u2149581322 a171799248898 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137439510530 a137439510530 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137439510530 a687195324418 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687195324418) ((2,3),true) ((3,2),false) (good_php_transport p5_41023 p4_3201 RUPResearch.KernelBase.u2149581322 a687195324418 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a689780564000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false),((4,3),false)}

def a689780564002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false),((4,3),false)}

def a689780564008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false),((4,3),false)}

def a689780564128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false),((4,3),false)}

def a689780564512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false),((4,3),false)}

def a689780566048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false),((4,3),false)}

def a689780596768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false),((4,3),false)}

def a689780695072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false),((4,3),false)}

def a689781088288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false),((4,3),false)}

def a689784791200 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((2,3),true),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false),((4,3),false)}

def a694075662882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),true),((4,2),false),((4,3),false)}

def a728435401250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r36 : RobS (insert first (PHP 5 4)) 1 (↑a689780564000 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a689780564000 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a689780564000 a689780564002 (by decide +kernel) (good_php_insert_witness (C := first) (U := a689780564002) ((2,3),true) ((4,1),false) (good_php_transport p5_30412 p4_0312 RUPResearch.KernelBase.u551912243818 a689780564002 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a689780564000 a689780564002 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689780564002) ((2,3),true) ((4,1),false) (good_php_transport p5_30412 p4_0312 RUPResearch.KernelBase.u551912243818 a689780564002 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689780564000 a689780564008 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689780564008) ((2,3),true) ((4,1),false) (good_php_transport p5_30412 p4_1302 RUPResearch.KernelBase.u551912243818 a689780564008 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689780564000 a689780564000 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a689780564000 a689780564128 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689780564128) ((2,3),true) ((4,1),false) (good_php_transport p5_30412 p4_3012 RUPResearch.KernelBase.u551911850602 a689780564128 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689780564000 a689780564512 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689780564512) ((2,3),true) ((4,1),false) (good_php_transport p5_31402 p4_0312 RUPResearch.KernelBase.u551912243818 a689780564512 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689780564000 a689780566048 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689780566048) ((2,3),true) ((4,1),false) (good_php_transport p5_31402 p4_1302 RUPResearch.KernelBase.u551912243818 a689780566048 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689780564000 a689780564000 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a689780564000 a689780596768 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689780596768) ((2,3),true) ((4,1),false) (good_php_transport p5_31402 p4_3012 RUPResearch.KernelBase.u551911850602 a689780596768 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689780564000 a689780695072 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689780695072) ((2,3),true) ((4,1),false) (good_php_transport p5_32401 p4_0312 RUPResearch.KernelBase.u551912243818 a689780695072 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689780564000 a689781088288 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689781088288) ((2,3),true) ((4,1),false) (good_php_transport p5_32401 p4_1302 RUPResearch.KernelBase.u551912243818 a689781088288 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689780564000 a689780564000 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a689780564000 a689784791200 ((2,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689784791200) ((2,3),true) ((2,3),true) (good_php_transport p5_30142 p4_0132 u621170172010 a689784791200 (by decide +kernel) good621170172010) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689780564000 a689780564000 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a689780564000 a689780564000 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a689780564000 a689780564000 ((3,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a689780564000 a689780564000 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a689780564000 a694075662882 ((4,0),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a694075662882) ((2,3),true) ((4,1),false) (good_php_transport p5_30142 p4_0132 u561055433322 a694075662882 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689780564000 a728435401250 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728435401250) ((4,1),false) ((4,1),false) (good_php_transport p5_34012 p4_1302 RUPResearch.KernelBase.u689889647210 a728435401250 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a689780564000 a689780564000 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a689780564000 a689780564000 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a148614684704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),false),((4,2),false)}

def a148614684706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),false),((4,2),false)}

def a148614684712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),false),((4,2),false)}

def a148614684832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),false),((4,2),false)}

def a148614685216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),false),((4,2),false)}

def a148614686752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),false),((4,2),false)}

def a148614717472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),false),((4,2),false)}

def a148614815776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),false),((4,2),false)}

def a148615208992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),false),((4,2),false)}

def a457860751520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r37 : RobS (insert first (PHP 5 4)) 1 (↑a148614684704 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a148614684704 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a148614684704 a148614684706 (by decide +kernel) (good_php_insert_witness (C := first) (U := a148614684706) ((2,3),true) ((4,1),false) (good_php_transport p5_30412 p4_0132 RUPResearch.KernelBase.u551911850602 a148614684706 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a148614684704 a148614684706 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148614684706) ((2,3),true) ((4,1),false) (good_php_transport p5_30412 p4_0132 RUPResearch.KernelBase.u551911850602 a148614684706 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a148614684704 a148614684712 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148614684712) ((2,3),true) ((4,1),false) (good_php_transport p5_34012 p4_0132 RUPResearch.KernelBase.u551912243818 a148614684712 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a148614684704 a148614684704 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a148614684704 a148614684832 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148614684832) ((2,3),true) ((4,1),false) (good_php_transport p5_34012 p4_0312 RUPResearch.KernelBase.u551912243818 a148614684832 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a148614684704 a148614685216 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148614685216) ((2,3),true) ((4,1),false) (good_php_transport p5_31402 p4_0132 RUPResearch.KernelBase.u551911850602 a148614685216 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a148614684704 a148614686752 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148614686752) ((2,3),true) ((4,1),false) (good_php_transport p5_34102 p4_0132 RUPResearch.KernelBase.u551912243818 a148614686752 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a148614684704 a148614684704 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a148614684704 a148614717472 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148614717472) ((2,3),true) ((4,1),false) (good_php_transport p5_34102 p4_0312 RUPResearch.KernelBase.u551912243818 a148614717472 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a148614684704 a148614815776 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148614815776) ((2,3),true) ((4,1),false) (good_php_transport p5_32401 p4_0132 RUPResearch.KernelBase.u551911850602 a148614815776 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a148614684704 a148615208992 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148615208992) ((2,3),true) ((4,1),false) (good_php_transport p5_34201 p4_0132 RUPResearch.KernelBase.u551912243818 a148615208992 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a148614684704 a148614684704 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a148614684704 a457860751520 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457860751520) ((4,1),false) ((4,1),false) (good_php_transport p5_43012 p4_0123 RUPResearch.KernelBase.u689889647210 a457860751520 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a148614684704 a148614684704 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a148614684704 a148614684704 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a148614684704 a148614684704 ((3,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a148614684704 a148614684704 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a148614684704 a148614684704 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a148614684704 a457860751520 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457860751520) ((4,1),false) ((4,1),false) (good_php_transport p5_43012 p4_0123 RUPResearch.KernelBase.u689889647210 a457860751520 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a148614684704 a148614684704 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a148614684704 a457860751520 ((4,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457860751520) ((4,1),false) ((4,1),false) (good_php_transport p5_43012 p4_0123 RUPResearch.KernelBase.u689889647210 a457860751520 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a140025274400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a140025274402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a140025274408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a140025274528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a140025274912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a140025276448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a140025307168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((2,1),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a174385012768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,1),false),((4,2),false)}

def a689785315488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((2,1),false),((2,2),false),((2,3),true),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false),((4,3),false)}

theorem r38 : RobS (insert first (PHP 5 4)) 1 (↑a140025274400 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a140025274400 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a140025274400 a140025274402 (by decide +kernel) (good_php_insert_witness (C := first) (U := a140025274402) ((2,3),true) ((4,1),false) (good_php_transport p5_30214 p4_0132 RUPResearch.KernelBase.u551912243818 a140025274402 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a140025274400 a140025274402 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140025274402) ((2,3),true) ((4,1),false) (good_php_transport p5_30214 p4_0132 RUPResearch.KernelBase.u551912243818 a140025274402 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140025274400 a140025274408 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140025274408) ((2,3),true) ((4,1),false) (good_php_transport p5_30214 p4_1032 RUPResearch.KernelBase.u551911850602 a140025274408 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140025274400 a140025274400 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140025274400 a140025274528 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140025274528) ((2,3),true) ((4,1),false) (good_php_transport p5_32014 p4_1302 RUPResearch.KernelBase.u551912243818 a140025274528 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140025274400 a140025274912 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140025274912) ((2,3),true) ((4,1),false) (good_php_transport p5_31204 p4_0132 RUPResearch.KernelBase.u551912243818 a140025274912 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140025274400 a140025276448 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140025276448) ((2,3),true) ((4,1),false) (good_php_transport p5_31204 p4_1032 RUPResearch.KernelBase.u551911850602 a140025276448 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140025274400 a140025274400 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140025274400 a140025307168 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140025307168) ((2,3),true) ((4,1),false) (good_php_transport p5_32104 p4_1302 RUPResearch.KernelBase.u551912243818 a140025307168 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140025274400 a689785446560 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689785446560) ((2,3),true) ((2,3),true) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u689889647210 a689785446560 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140025274400 a140025274400 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140025274400 a140025274400 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a140025274400 a689785315488 ((2,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689785315488) ((2,3),true) ((2,3),true) (good_php_transport p5_30124 p4_3012 u561055433322 a689785315488 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140025274400 a140025274400 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140025274400 a140025274400 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a140025274400 a140025274400 ((3,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140025274400 a140025274400 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140025274400 a148615208992 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148615208992) ((2,3),true) ((4,1),false) (good_php_transport p5_34201 p4_0132 RUPResearch.KernelBase.u551912243818 a148615208992 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140025274400 a174385012768 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174385012768) ((4,1),false) ((4,1),false) (good_php_transport p5_32401 p4_1032 RUPResearch.KernelBase.u551911850602 a174385012768 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140025274400 a140025274400 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140025274400 a689781088288 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689781088288) ((2,3),true) ((4,1),false) (good_php_transport p5_32401 p4_1302 RUPResearch.KernelBase.u551912243818 a689781088288 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a8768782850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a8768782858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a8768782882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a8768782978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a8768784898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a8768791042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a8768815618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false)}

def a43128521218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a146207736322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false),((4,2),false)}

def a558524596738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false),((4,3),false)}

def a559598371458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,3),true),((4,0),false),((4,3),false)}

def a560135242370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,0),false),((4,3),false)}

theorem r39 : RobS (insert first (PHP 5 4)) 1 (↑a8768782850 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8768782850 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8768782850 a8768782858 (by decide +kernel) (good_php_insert_witness (C := first) (U := a8768782858) ((3,2),false) ((4,1),false) (good_php_transport p5_20314 p4_1230 RUPResearch.KernelBase.u551911850602 a8768782858 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8768782850 a8768782850 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8768782850 a8768782858 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8768782858) ((3,2),false) ((4,1),false) (good_php_transport p5_20314 p4_1230 RUPResearch.KernelBase.u551911850602 a8768782858 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8768782850 a8768782882 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8768782882) ((3,2),false) ((4,1),false) (good_php_transport p5_23014 p4_1230 RUPResearch.KernelBase.u551912243818 a8768782882 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8768782850 a8768782978 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8768782978) ((3,2),false) ((4,1),false) (good_php_transport p5_23014 p4_1320 RUPResearch.KernelBase.u551912243818 a8768782978 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8768782850 a8768782850 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8768782850 a8768784898 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8768784898) ((3,2),false) ((4,1),false) (good_php_transport p5_21304 p4_1230 RUPResearch.KernelBase.u551911850602 a8768784898 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8768782850 a8768791042 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8768791042) ((3,2),false) ((4,1),false) (good_php_transport p5_23104 p4_1230 RUPResearch.KernelBase.u551912243818 a8768791042 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8768782850 a8768815618 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8768815618) ((3,2),false) ((4,1),false) (good_php_transport p5_23104 p4_1320 RUPResearch.KernelBase.u551912243818 a8768815618 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inr (branch_weaken a8768782850 a8768782850 ((2,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8768782850 a8768782850 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8768782850 a8768782850 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8768782850 a8768782850 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8768782850 a8768782850 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8768782850 a8768782850 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8768782850 a560135242370 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560135242370) ((3,2),false) ((3,2),false) (good_php_transport p5_32014 p4_1203 RUPResearch.KernelBase.u689889647210 a560135242370 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inr (branch_weaken a8768782850 a559598371458 ((3,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a559598371458) ((3,2),false) ((4,1),false) (good_php_transport p5_20134 p4_3210 u561055433322 a559598371458 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8768782850 a8768782850 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8768782850 a43128521218 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43128521218) ((4,1),false) ((4,1),false) (good_php_transport p5_23401 p4_1230 RUPResearch.KernelBase.u551911850602 a43128521218 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8768782850 a146207736322 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146207736322) ((3,2),false) ((4,1),false) (good_php_transport p5_23401 p4_1230 RUPResearch.KernelBase.u551912243818 a146207736322 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8768782850 a558524596738 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558524596738) ((3,2),false) ((4,1),false) (good_php_transport p5_23401 p4_1320 RUPResearch.KernelBase.u551912243818 a558524596738 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a140024881184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a140024881186 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a140024881192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a140024881312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a140024881696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a140024883232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a140024913952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((2,0),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a174384619552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,1),false),((4,2),false)}

theorem r40 : RobS (insert first (PHP 5 4)) 1 (↑a140024881184 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a140024881184 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a140024881184 a140024881186 (by decide +kernel) (good_php_insert_witness (C := first) (U := a140024881186) ((2,3),true) ((4,1),false) (good_php_transport p5_30214 p4_0132 RUPResearch.KernelBase.u551911850602 a140024881186 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a140024881184 a140024881186 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140024881186) ((2,3),true) ((4,1),false) (good_php_transport p5_30214 p4_0132 RUPResearch.KernelBase.u551911850602 a140024881186 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024881184 a140024881192 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140024881192) ((2,3),true) ((4,1),false) (good_php_transport p5_32014 p4_0132 RUPResearch.KernelBase.u551912243818 a140024881192 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024881184 a140024881184 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024881184 a140024881312 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140024881312) ((2,3),true) ((4,1),false) (good_php_transport p5_32014 p4_0312 RUPResearch.KernelBase.u551912243818 a140024881312 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024881184 a140024881696 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140024881696) ((2,3),true) ((4,1),false) (good_php_transport p5_31204 p4_0132 RUPResearch.KernelBase.u551911850602 a140024881696 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024881184 a140024883232 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140024883232) ((2,3),true) ((4,1),false) (good_php_transport p5_32104 p4_0132 RUPResearch.KernelBase.u551912243818 a140024883232 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024881184 a140024881184 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024881184 a140024913952 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140024913952) ((2,3),true) ((4,1),false) (good_php_transport p5_32104 p4_0312 RUPResearch.KernelBase.u551912243818 a140024913952 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024881184 a140024881184 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024881184 a689785446560 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689785446560) ((2,3),true) ((2,3),true) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u689889647210 a689785446560 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024881184 a140024881184 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024881184 a174393272360 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174393272360) ((4,1),false) ((4,1),false) (good_php_transport p5_32014 p4_0312 RUPResearch.KernelBase.u689889647210 a174393272360 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024881184 a140024881184 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024881184 a140024881184 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a140024881184 a140024881184 ((3,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024881184 a140024881184 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024881184 a148614815776 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148614815776) ((2,3),true) ((4,1),false) (good_php_transport p5_32401 p4_0132 RUPResearch.KernelBase.u551911850602 a148614815776 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024881184 a174384619552 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174384619552) ((4,1),false) ((4,1),false) (good_php_transport p5_32401 p4_0132 RUPResearch.KernelBase.u551912243818 a174384619552 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024881184 a140024881184 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024881184 a689780695072 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689780695072) ((2,3),true) ((4,1),false) (good_php_transport p5_32401 p4_0312 RUPResearch.KernelBase.u551912243818 a689780695072 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a10782048770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a10782048778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a10782048802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a10782048898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a10782050818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a10782056962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a10782081538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a45141787138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,1),false)}

def a45208898058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),true),((3,3),false),((4,0),false),((4,1),false)}

def a45745768970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a148221002242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,2),false)}

def a560537862658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

theorem r41 : RobS (insert first (PHP 5 4)) 1 (↑a10782048770 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a10782048770 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10782048770 a10782048778 (by decide +kernel) (good_php_insert_witness (C := first) (U := a10782048778) ((3,2),false) ((4,1),false) (good_php_transport p5_20314 p4_1320 RUPResearch.KernelBase.u551912243818 a10782048778 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10782048770 a10782048770 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10782048770 a10782048778 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10782048778) ((3,2),false) ((4,1),false) (good_php_transport p5_20314 p4_1320 RUPResearch.KernelBase.u551912243818 a10782048778 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10782048770 a10782048802 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10782048802) ((3,2),false) ((4,1),false) (good_php_transport p5_20314 p4_2310 RUPResearch.KernelBase.u551912243818 a10782048802 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10782048770 a10782048898 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10782048898) ((3,2),false) ((4,1),false) (good_php_transport p5_20314 p4_3120 RUPResearch.KernelBase.u551911850602 a10782048898 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10782048770 a10782048770 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10782048770 a10782050818 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10782050818) ((3,2),false) ((4,1),false) (good_php_transport p5_21304 p4_1320 RUPResearch.KernelBase.u551912243818 a10782050818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10782048770 a10782056962 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10782056962) ((3,2),false) ((4,1),false) (good_php_transport p5_21304 p4_2310 RUPResearch.KernelBase.u551912243818 a10782056962 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10782048770 a10782081538 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10782081538) ((3,2),false) ((4,1),false) (good_php_transport p5_21304 p4_3120 RUPResearch.KernelBase.u551911850602 a10782081538 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inr (branch_weaken a10782048770 a10782048770 ((2,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10782048770 a10782048770 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10782048770 a10782048770 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10782048770 a10782048770 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10782048770 a10782048770 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a10782048770 a45208898058 ((3,1),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45208898058) ((4,1),false) ((4,1),false) (good_php_transport p5_20134 p4_1230 u561055433322 a45208898058 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10782048770 a45745768970 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45745768970) ((3,2),false) ((3,2),false) (good_php_transport p5_32014 p4_2301 RUPResearch.KernelBase.u689889647210 a45745768970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10782048770 a10782048770 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10782048770 a10782048770 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10782048770 a45141787138 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45141787138) ((4,1),false) ((4,1),false) (good_php_transport p5_24301 p4_1320 RUPResearch.KernelBase.u551912243818 a45141787138 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10782048770 a148221002242 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148221002242) ((3,2),false) ((4,1),false) (good_php_transport p5_24301 p4_2310 RUPResearch.KernelBase.u551912243818 a148221002242 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10782048770 a560537862658 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560537862658) ((3,2),false) ((4,1),false) (good_php_transport p5_23401 p4_3120 RUPResearch.KernelBase.u551911850602 a560537862658 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))

def a174392877088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,1),false),((4,2),false)}

def a174392877090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,1),false),((4,2),false)}

def a174392877096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,1),false),((4,2),false)}

def a174392877216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,1),false),((4,2),false)}

def a174392877600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,2),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,1),false),((4,2),false)}

def a174392879136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,2),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,1),false),((4,2),false)}

def a174392909856 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,1),false),((4,2),false)}

def a174393141288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,1),true),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,1),false),((4,2),false)}

def a449270816928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r42 : RobS (insert first (PHP 5 4)) 1 (↑a174392877088 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a174392877088 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a174392877088 a174392877090 (by decide +kernel) (good_php_insert_witness (C := first) (U := a174392877090) ((4,1),false) ((4,1),false) good174392877090 (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a174392877088 a174392877090 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174392877090) ((4,1),false) ((4,1),false) good174392877090 (by decide +kernel)))
  · exact Or.inl (branch_weaken a174392877088 a174392877096 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174392877096) ((4,1),false) ((4,1),false) (good_php_transport p5_01432 p4_0321 u174392877216 a174392877096 (by decide +kernel) good174392877216) (by decide +kernel)))
  · exact Or.inl (branch_weaken a174392877088 a174392877088 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a174392877088 a174392877216 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174392877216) ((4,1),false) ((4,1),false) good174392877216 (by decide +kernel)))
  · exact Or.inl (branch_weaken a174392877088 a174392877600 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174392877600) ((4,1),false) ((4,1),false) (good_php_transport p5_10234 p4_0123 u174392877090 a174392877600 (by decide +kernel) good174392877090) (by decide +kernel)))
  · exact Or.inl (branch_weaken a174392877088 a174392879136 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174392879136) ((4,1),false) ((4,1),false) (good_php_transport p5_10432 p4_0321 u174392877216 a174392879136 (by decide +kernel) good174392877216) (by decide +kernel)))
  · exact Or.inl (branch_weaken a174392877088 a174392877088 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a174392877088 a174392909856 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174392909856) ((4,1),false) ((4,1),false) (good_php_transport p5_10234 p4_0123 u174392877216 a174392909856 (by decide +kernel) good174392877216) (by decide +kernel)))
  · exact Or.inl (branch_weaken a174392877088 a174393272360 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174393272360) ((4,1),false) ((4,1),false) (good_php_transport p5_32014 p4_0312 RUPResearch.KernelBase.u689889647210 a174393272360 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inr (branch_weaken a174392877088 a174393141288 ((2,1),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174393141288) ((4,1),false) ((4,1),false) (good_php_transport p5_30124 p4_1032 u561055433322 a174393141288 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a174392877088 a174392877088 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a174392877088 a174392877088 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a174392877088 a174392877088 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a174392877088 a174392877088 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a174392877088 a174392877088 ((3,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a174392877088 a174392877088 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a174392877088 a457860751520 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457860751520) ((4,1),false) ((4,1),false) (good_php_transport p5_43012 p4_0123 RUPResearch.KernelBase.u689889647210 a457860751520 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a174392877088 a174392877088 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a174392877088 a174392877088 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a174392877088 a449270816928 ((4,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a449270816928) ((4,1),false) ((4,1),false) (good_php_transport p5_30142 p4_3012 u561055433322 a449270816928 (by decide +kernel) good561055433322) (by decide +kernel)))

def a552045936746 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552045937258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552045938794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552045944938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552046067818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,0),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552046461034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,1),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552048033898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,2),false),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a560635871338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,0),false),((4,3),false)}

def a560652780138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,3),false),((4,0),false),((4,3),false)}

def a561189651050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a586405675114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a689484890218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,2),false),((4,3),false)}

theorem r43 : RobS (insert first (PHP 5 4)) 1 (↑a552045936746 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a552045936746 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a552045936746 a552045937258 (by decide +kernel) (good_php_insert_witness (C := first) (U := a552045937258) ((3,2),false) ((4,1),false) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u551912243818 a552045937258 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a552045936746 a552045936746 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552045936746 a552045937258 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552045937258) ((3,2),false) ((4,1),false) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u551912243818 a552045937258 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045938794 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552045938794) ((3,2),false) ((4,1),false) (good_php_transport p5_01324 p4_1023 RUPResearch.KernelBase.u551911850602 a552045938794 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045944938 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552045944938) ((3,2),false) ((4,1),false) (good_php_transport p5_03124 p4_1203 RUPResearch.KernelBase.u551912243818 a552045944938 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552045936746 a552046067818 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552046067818) ((3,2),false) ((4,1),false) (good_php_transport p5_02314 p4_0123 RUPResearch.KernelBase.u551912243818 a552046067818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552046461034 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552046461034) ((3,2),false) ((4,1),false) (good_php_transport p5_02314 p4_1023 RUPResearch.KernelBase.u551911850602 a552046461034 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552048033898 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552048033898) ((3,2),false) ((4,1),false) (good_php_transport p5_03214 p4_1203 RUPResearch.KernelBase.u551912243818 a552048033898 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a552045936746 a560652780138 ((3,0),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560652780138) ((3,2),false) ((4,1),false) (good_php_transport p5_01234 p4_0213 u561055433322 a560652780138 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552045936746 a561189651050 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561189651050) ((3,2),false) ((3,2),false) (good_php_transport p5_03124 p4_1203 RUPResearch.KernelBase.u689889647210 a561189651050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552045936746 a560635871338 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560635871338) ((3,2),false) ((4,1),false) (good_php_transport p5_04312 p4_0123 RUPResearch.KernelBase.u551912243818 a560635871338 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a586405675114 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586405675114) ((4,1),false) ((4,1),false) (good_php_transport p5_03412 p4_1023 RUPResearch.KernelBase.u551911850602 a586405675114 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a689484890218 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689484890218) ((3,2),false) ((4,1),false) (good_php_transport p5_03412 p4_1203 RUPResearch.KernelBase.u551912243818 a689484890218 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a552045936746 a552045936746 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a551945273450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551945273962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551945275498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551945281642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551945404522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551945797738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,1),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551947370602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a560535208042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a586305011818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,1),false),((4,3),false)}

def a586372647018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,1),false),((2,3),false),((3,0),false),((3,1),true),((3,3),false),((4,1),false),((4,3),false)}

def a586909517930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,1),false),((2,3),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

def a689384226922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,2),false),((4,3),false)}

theorem r44 : RobS (insert first (PHP 5 4)) 1 (↑a551945273450 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a551945273450 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551945273450 a551945273962 (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945273962) ((3,2),false) ((4,1),false) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u551911850602 a551945273962 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551945273450 a551945273450 ((0,3),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a551945273962 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945273962) ((3,2),false) ((4,1),false) (good_php_transport p5_01324 p4_0123 RUPResearch.KernelBase.u551911850602 a551945273962 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945275498 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945275498) ((3,2),false) ((4,1),false) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u551912243818 a551945275498 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945281642 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945281642) ((3,2),false) ((4,1),false) (good_php_transport p5_03124 p4_0213 RUPResearch.KernelBase.u551912243818 a551945281642 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((1,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a551945404522 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945404522) ((3,2),false) ((4,1),false) (good_php_transport p5_02314 p4_0123 RUPResearch.KernelBase.u551911850602 a551945404522 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945797738 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551945797738) ((3,2),false) ((4,1),false) (good_php_transport p5_03214 p4_0123 RUPResearch.KernelBase.u551912243818 a551945797738 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551947370602 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551947370602) ((3,2),false) ((4,1),false) (good_php_transport p5_03214 p4_0213 RUPResearch.KernelBase.u551912243818 a551947370602 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a551945273450 a586372647018 ((3,1),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586372647018) ((4,1),false) ((4,1),false) (good_php_transport p5_01234 p4_1203 u561055433322 a586372647018 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a586909517930 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586909517930) ((3,2),false) ((3,2),false) (good_php_transport p5_03124 p4_0213 RUPResearch.KernelBase.u689889647210 a586909517930 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551945273450 a560535208042 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560535208042) ((3,2),false) ((4,1),false) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u551911850602 a560535208042 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a586305011818 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586305011818) ((4,1),false) ((4,1),false) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u551912243818 a586305011818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a689384226922 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689384226922) ((3,2),false) ((4,1),false) (good_php_transport p5_03412 p4_0213 RUPResearch.KernelBase.u551912243818 a689384226922 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a551945273450 a551945273450 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a140024750240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a140024750752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a140024752288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,1),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a140024783008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a174384488608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,1),false),((4,2),false)}

theorem r45 : RobS (insert first (PHP 5 4)) 1 (↑a140024750240 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a140024750240 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a140024750240 a174385014950 (by decide +kernel) (good_php_insert_witness (C := first) (U := a174385014950) ((4,1),false) ((4,1),false) (good_php_transport p5_30124 p4_0312 RUPResearch.KernelBase.u689889647210 a174385014950 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a140024750240 a174385014950 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174385014950) ((4,1),false) ((4,1),false) (good_php_transport p5_30124 p4_0312 RUPResearch.KernelBase.u689889647210 a174385014950 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024750240 a148614816425 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148614816425) ((2,3),true) ((4,1),false) (good_php_transport p5_30124 p4_1302 RUPResearch.KernelBase.u689889647210 a148614816425 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024750240 a140024750240 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024750240 a140024750240 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024750240 a140024750752 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140024750752) ((2,3),true) ((4,1),false) (good_php_transport p5_31024 p4_0312 RUPResearch.KernelBase.u551912243818 a140024750752 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024750240 a140024752288 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140024752288) ((2,3),true) ((4,1),false) (good_php_transport p5_31024 p4_1302 RUPResearch.KernelBase.u551912243818 a140024752288 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024750240 a140024750240 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024750240 a140024783008 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140024783008) ((2,3),true) ((4,1),false) (good_php_transport p5_30124 p4_3012 RUPResearch.KernelBase.u551911850602 a140024783008 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024750240 a140024881312 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140024881312) ((2,3),true) ((4,1),false) (good_php_transport p5_32014 p4_0312 RUPResearch.KernelBase.u551912243818 a140024881312 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024750240 a140025274528 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140025274528) ((2,3),true) ((4,1),false) (good_php_transport p5_32014 p4_1302 RUPResearch.KernelBase.u551912243818 a140025274528 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024750240 a140024750240 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024750240 a174392877216 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174392877216) ((4,1),false) ((4,1),false) good174392877216 (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024750240 a140024750240 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024750240 a140024750240 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a140024750240 a140024750240 ((3,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024750240 a140024750240 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024750240 a148614684832 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148614684832) ((2,3),true) ((4,1),false) (good_php_transport p5_34012 p4_0312 RUPResearch.KernelBase.u551912243818 a148614684832 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024750240 a174384488608 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174384488608) ((4,1),false) ((4,1),false) (good_php_transport p5_34012 p4_1302 RUPResearch.KernelBase.u551912243818 a174384488608 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024750240 a140024750240 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024750240 a689780564128 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689780564128) ((2,3),true) ((4,1),false) (good_php_transport p5_30412 p4_3012 RUPResearch.KernelBase.u551911850602 a689780564128 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))

def a140024750120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a140024750632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a140024752168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a140024782888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((1,3),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

def a148614816297 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),false),((4,2),false)}

def a174384488488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,1),false),((4,2),false)}

theorem r46 : RobS (insert first (PHP 5 4)) 1 (↑a140024750120 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a140024750120 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a140024750120 a148614816297 (by decide +kernel) (good_php_insert_witness (C := first) (U := a148614816297) ((2,3),true) ((4,1),false) (good_php_transport p5_31204 p4_0312 u561055433322 a148614816297 (by decide +kernel) good561055433322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a140024750120 a148614816297 ((0,0),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148614816297) ((2,3),true) ((4,1),false) (good_php_transport p5_31204 p4_0312 u561055433322 a148614816297 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024750120 a140024750120 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024750120 a140024750120 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024750120 a148614816425 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148614816425) ((2,3),true) ((4,1),false) (good_php_transport p5_30124 p4_1302 RUPResearch.KernelBase.u689889647210 a148614816425 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024750120 a140024750632 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140024750632) ((2,3),true) ((4,1),false) (good_php_transport p5_31024 p4_0132 RUPResearch.KernelBase.u551912243818 a140024750632 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024750120 a140024752168 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140024752168) ((2,3),true) ((4,1),false) (good_php_transport p5_30124 p4_1032 RUPResearch.KernelBase.u551911850602 a140024752168 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024750120 a140024750120 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024750120 a140024782888 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140024782888) ((2,3),true) ((4,1),false) (good_php_transport p5_30124 p4_1302 RUPResearch.KernelBase.u551912243818 a140024782888 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024750120 a140024881192 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140024881192) ((2,3),true) ((4,1),false) (good_php_transport p5_32014 p4_0132 RUPResearch.KernelBase.u551912243818 a140024881192 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024750120 a140025274408 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140025274408) ((2,3),true) ((4,1),false) (good_php_transport p5_30214 p4_1032 RUPResearch.KernelBase.u551911850602 a140025274408 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024750120 a140024750120 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024750120 a174392877096 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174392877096) ((4,1),false) ((4,1),false) (good_php_transport p5_01432 p4_0321 u174392877216 a174392877096 (by decide +kernel) good174392877216) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024750120 a140024750120 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024750120 a140024750120 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a140024750120 a140024750120 ((3,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024750120 a140024750120 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024750120 a148614684712 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148614684712) ((2,3),true) ((4,1),false) (good_php_transport p5_34012 p4_0132 RUPResearch.KernelBase.u551912243818 a148614684712 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024750120 a174384488488 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174384488488) ((4,1),false) ((4,1),false) (good_php_transport p5_30412 p4_1032 RUPResearch.KernelBase.u551911850602 a174384488488 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140024750120 a140024750120 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140024750120 a689780564008 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689780564008) ((2,3),true) ((4,1),false) (good_php_transport p5_30412 p4_1302 RUPResearch.KernelBase.u551912243818 a689780564008 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))

def a10771104425 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a10771106473 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a10771112617 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a10771137193 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a10771628713 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((3,3),false),((4,0),false)}

def a10773201577 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false)}

def a10779493033 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a45130842793 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false),((4,1),false)}

def a45735348905 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a148210057897 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false),((4,2),false)}

def a560526918313 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

theorem r47 : RobS (insert first (PHP 5 4)) 1 (↑a10771104425 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a10771104425 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10771104425 a10771106473 (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771106473) ((2,3),true) ((3,2),false) (good_php_transport p5_01324 p4_1320 RUPResearch.KernelBase.u551912243818 a10771106473 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a10771104425 a10771104425 ((0,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10771104425 a10771104425 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10771104425 a10771104425 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10771104425 a10771104425 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10771104425 a10771104425 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10771104425 a10771106473 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771106473) ((2,3),true) ((3,2),false) (good_php_transport p5_01324 p4_1320 RUPResearch.KernelBase.u551912243818 a10771106473 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a10771112617 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771112617) ((2,3),true) ((3,2),false) (good_php_transport p5_01324 p4_2310 RUPResearch.KernelBase.u551912243818 a10771112617 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a10771137193 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771137193) ((2,3),true) ((3,2),false) (good_php_transport p5_01324 p4_3120 RUPResearch.KernelBase.u551911850602 a10771137193 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a10771104425 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10771104425 a10771628713 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10771628713) ((2,3),true) ((3,2),false) (good_php_transport p5_02314 p4_1320 RUPResearch.KernelBase.u551912243818 a10771628713 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a10773201577 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10773201577) ((2,3),true) ((3,2),false) (good_php_transport p5_02314 p4_2310 RUPResearch.KernelBase.u551912243818 a10773201577 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a10779493033 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10779493033) ((3,2),false) ((4,1),false) (good_php_transport p5_02314 p4_3120 RUPResearch.KernelBase.u551911850602 a10779493033 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a10771104425 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10771104425 a148614816425 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148614816425) ((2,3),true) ((4,1),false) (good_php_transport p5_30124 p4_1302 RUPResearch.KernelBase.u689889647210 a148614816425 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a45735348905 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45735348905) ((3,2),false) ((3,2),false) (good_php_transport p5_30124 p4_2301 RUPResearch.KernelBase.u689889647210 a45735348905 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a10771104425 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10771104425 a10771104425 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10771104425 a45130842793 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45130842793) ((4,1),false) ((4,1),false) (good_php_transport p5_04312 p4_1320 RUPResearch.KernelBase.u551912243818 a45130842793 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a148210057897 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148210057897) ((2,3),true) ((3,2),false) (good_php_transport p5_04312 p4_2310 RUPResearch.KernelBase.u551912243818 a148210057897 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10771104425 a560526918313 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560526918313) ((2,3),true) ((3,2),false) (good_php_transport p5_03412 p4_3120 RUPResearch.KernelBase.u551911850602 a560526918313 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))

#print axioms r47

end RUPResearch.KernelDominance8
