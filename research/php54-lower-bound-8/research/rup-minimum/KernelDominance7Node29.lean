import KernelDominance7Node28

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a549755813896 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,3),false)}

def a549755814408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((4,3),false)}

def a549755815944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((4,3),false)}

def a549755846664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((4,3),false)}

def a584115552264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,1),false),((4,3),false)}

theorem r464 : RobS (insert first (PHP 5 4)) 3 (↑a549755813896 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549755813896 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755813896 a549755813898 (by decide +kernel) (cube_mono a549755813898 a551911719018 (by decide +kernel) r390))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755813896 a549755813898 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813898 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a549755813896 a549755813896 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755813896 a549755813928 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813928 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a549755813896 a549755814024 ((0,3),false) (by decide +kernel) (by decide +kernel) r231)
  · exact Or.inl (branch_weaken a549755813896 a549755814408 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549755815938 a549755814408 (by decide +kernel) (by decide +kernel) r366))
  · exact Or.inl (branch_weaken a549755813896 a549755815944 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755815944 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a549755813896 a549755822088 ((1,2),false) (by decide +kernel) (by decide +kernel) r357)
  · exact Or.inl (branch_weaken a549755813896 a549755846664 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846664 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a549755813896 a549755944968 ((2,0),false) (by decide +kernel) (by decide +kernel) r333)
  · exact Or.inl (branch_weaken a549755813896 a549756338184 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549756338184 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a549755813896 a549757911048 ((2,2),false) (by decide +kernel) (by decide +kernel) r331)
  · exact Or.inl (branch_weaken a549755813896 a549764202504 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202504 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a549755813896 a549789368328 ((3,0),false) (by decide +kernel) (by decide +kernel) r266)
  · exact Or.inl (branch_weaken a549755813896 a549890031624 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031624 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a549755813896 a550292684808 ((3,2),false) (by decide +kernel) (by decide +kernel) r265)
  · exact Or.inl (branch_weaken a549755813896 a551903297544 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297544 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a549755813896 a558345748488 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748488 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a549755813896 a584115552264 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a584115552264) (by decide +kernel) (transport p5_40123 p4_1302 a522 a584115552264 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a549755813896 a687194767368 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767368 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a549755813896 a549755813896 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549755813890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,3),false)}

def a549755814402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,3),false)}

def a549755846658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,3),false)}

def a584115552258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,1),false),((4,3),false)}

theorem r465 : RobS (insert first (PHP 5 4)) 3 (↑a549755813890 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a549755813890 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549755813890 a549755813898 (by decide +kernel) (cube_mono a549755813898 a551911719018 (by decide +kernel) r390))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549755813890 a549755813890 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549755813890 a549755813898 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813898 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a549755813890 a549755813922 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755813922 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a549755813890 a549755814018 ((0,3),false) (by decide +kernel) (by decide +kernel) r232)
  · exact Or.inl (branch_weaken a549755813890 a549755814402 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755814402 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813890 a549755815938 ((1,1),false) (by decide +kernel) (by decide +kernel) r366)
  · exact Or.inl (branch_weaken a549755813890 a549755822082 ((1,2),false) (by decide +kernel) (by decide +kernel) r358)
  · exact Or.inl (branch_weaken a549755813890 a549755846658 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755846658 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a549755813890 a549755944962 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549755944962 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813890 a549756338178 ((2,1),false) (by decide +kernel) (by decide +kernel) r339)
  · exact Or.inl (branch_weaken a549755813890 a549757911042 ((2,2),false) (by decide +kernel) (by decide +kernel) r338)
  · exact Or.inl (branch_weaken a549755813890 a549764202498 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764202498 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a549755813890 a549789368322 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368322 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813890 a549890031618 ((3,1),false) (by decide +kernel) (by decide +kernel) r268)
  · exact Or.inl (branch_weaken a549755813890 a550292684802 ((3,2),false) (by decide +kernel) (by decide +kernel) r270)
  · exact Or.inl (branch_weaken a549755813890 a551903297538 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297538 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a549755813890 a558345748482 ((4,0),false) (by decide +kernel) (by decide +kernel) r235)
  · exact Or.inl (branch_weaken a549755813890 a584115552258 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a584115552258) (by decide +kernel) (transport p5_40123 p4_1302 a8202 a584115552258 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a549755813890 a687194767362 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767362 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a549755813890 a549755813890 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137438953480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,2),false)}

def a137438953992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((4,2),false)}

def a137438955528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((4,2),false)}

def a137438961672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((4,2),false)}

def a171798691848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,1),false),((4,2),false)}

theorem r466 : RobS (insert first (PHP 5 4)) 3 (↑a137438953480 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a137438953480 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137438953480 a137438953482 (by decide +kernel) (cube_mono a137438953482 a137977929882 (by decide +kernel) r391))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137438953480 a137438953482 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953482 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a137438953480 a137438953480 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953480 a137438953512 ((0,2),false) (by decide +kernel) (by decide +kernel) r233)
  · exact Or.inl (branch_weaken a137438953480 a137438953608 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953608 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a137438953480 a137438953992 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137438955522 a137438953992 (by decide +kernel) (by decide +kernel) r367))
  · exact Or.inl (branch_weaken a137438953480 a137438955528 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438955528 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a137438953480 a137438961672 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961672 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a137438953480 a137438986248 ((1,3),false) (by decide +kernel) (by decide +kernel) r345)
  · exact Or.inl (branch_weaken a137438953480 a137439084552 ((2,0),false) (by decide +kernel) (by decide +kernel) r334)
  · exact Or.inl (branch_weaken a137438953480 a137439477768 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439477768 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a137438953480 a137441050632 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050632 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a137438953480 a137447342088 ((2,3),false) (by decide +kernel) (by decide +kernel) r332)
  · exact Or.inl (branch_weaken a137438953480 a137472507912 ((3,0),false) (by decide +kernel) (by decide +kernel) r272)
  · exact Or.inl (branch_weaken a137438953480 a137573171208 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171208 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a137438953480 a137975824392 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824392 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a137438953480 a139586437128 ((3,3),false) (by decide +kernel) (by decide +kernel) r244)
  · exact Or.inl (branch_weaken a137438953480 a146028888072 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888072 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a137438953480 a171798691848 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a171798691848) (by decide +kernel) (transport p5_40123 p4_1203 a522 a171798691848 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a137438953480 a137438953480 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953480 a687194767368 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767368 a713099315208 (by decide +kernel) r386))

def a137438953474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,2),false)}

def a137438953986 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,2),false)}

def a137438961666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((4,2),false)}

def a171798691842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,1),false),((4,2),false)}

theorem r467 : RobS (insert first (PHP 5 4)) 3 (↑a137438953474 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a137438953474 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137438953474 a137438953482 (by decide +kernel) (cube_mono a137438953482 a137977929882 (by decide +kernel) r391))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137438953474 a137438953474 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953474 a137438953482 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953482 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a137438953474 a137438953506 ((0,2),false) (by decide +kernel) (by decide +kernel) r234)
  · exact Or.inl (branch_weaken a137438953474 a137438953602 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953602 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a137438953474 a137438953986 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438953986 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953474 a137438955522 ((1,1),false) (by decide +kernel) (by decide +kernel) r367)
  · exact Or.inl (branch_weaken a137438953474 a137438961666 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137438961666 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a137438953474 a137438986242 ((1,3),false) (by decide +kernel) (by decide +kernel) r346)
  · exact Or.inl (branch_weaken a137438953474 a137439084546 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137439084546 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953474 a137439477762 ((2,1),false) (by decide +kernel) (by decide +kernel) r340)
  · exact Or.inl (branch_weaken a137438953474 a137441050626 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441050626 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a137438953474 a137447342082 ((2,3),false) (by decide +kernel) (by decide +kernel) r337)
  · exact Or.inl (branch_weaken a137438953474 a137472507906 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507906 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a137438953474 a137573171202 ((3,1),false) (by decide +kernel) (by decide +kernel) r274)
  · exact Or.inl (branch_weaken a137438953474 a137975824386 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824386 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a137438953474 a139586437122 ((3,3),false) (by decide +kernel) (by decide +kernel) r245)
  · exact Or.inl (branch_weaken a137438953474 a146028888066 ((4,0),false) (by decide +kernel) (by decide +kernel) r236)
  · exact Or.inl (branch_weaken a137438953474 a171798691842 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a171798691842) (by decide +kernel) (transport p5_40123 p4_1203 a8202 a171798691842 (by decide +kernel) RUPResearch.KernelBase.r31)))
  · exact Or.inl (branch_weaken a137438953474 a137438953474 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137438953474 a687194767362 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687194767362 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a8589934594 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,0),false)}

def a8589935106 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((4,0),false)}

def a8589936642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((4,0),false)}

def a8589942786 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((4,0),false)}

def a8589967362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((4,0),false)}

def a42949672962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,0),false),((4,1),false)}

theorem r468 : RobS (insert first (PHP 5 4)) 3 (↑a8589934594 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8589934594 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934594 a8589934602 (by decide +kernel) r239)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934594 a8589934594 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934594 a8589934602 ((0,1),false) (by decide +kernel) (by decide +kernel) r239)
  · exact Or.inl (branch_weaken a8589934594 a8589934626 ((0,2),false) (by decide +kernel) (by decide +kernel) r238)
  · exact Or.inl (branch_weaken a8589934594 a8589934722 ((0,3),false) (by decide +kernel) (by decide +kernel) r237)
  · exact Or.inl (branch_weaken a8589934594 a8589935106 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935106 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8589934594 a8589936642 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936642 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a8589934594 a8589942786 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589942786 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a8589934594 a8589967362 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589967362 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a8589934594 a8590065666 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065666 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a8589934594 a8590458882 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458882 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8589934594 a8592031746 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592031746 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8589934594 a8598323202 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598323202 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a8589934594 a8623489026 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489026 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a8589934594 a8724152322 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152322 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a8589934594 a9126805506 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805506 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a8589934594 a10737418242 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418242 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a8589934594 a8589934594 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934594 a42949672962 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a42949672962) (by decide +kernel) (transport p5_40123 p4_0123 a522 a42949672962 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a8589934594 a146028888066 ((4,2),false) (by decide +kernel) (by decide +kernel) r236)
  · exact Or.inl (branch_weaken a8589934594 a558345748482 ((4,3),false) (by decide +kernel) (by decide +kernel) r235)

def a8589934600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,0),false)}

def a8589935112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((4,0),false)}

def a8589936648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((4,0),false)}

def a42949672968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,0),false),((4,1),false)}

theorem r469 : RobS (insert first (PHP 5 4)) 3 (↑a8589934600 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a8589934600 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8589934600 a8589934602 (by decide +kernel) r239)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8589934600 a8589934602 ((0,0),false) (by decide +kernel) (by decide +kernel) r239)
  · exact Or.inl (branch_weaken a8589934600 a8589934600 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934600 a8589934632 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934632 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a8589934600 a8589934728 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589934728 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a8589934600 a8589935112 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589935112 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a8589934600 a8589936648 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8589936648 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a8589934600 a8589942792 ((1,2),false) (by decide +kernel) (by decide +kernel) r359)
  · exact Or.inl (branch_weaken a8589934600 a8589967368 ((1,3),false) (by decide +kernel) (by decide +kernel) r347)
  · exact Or.inl (branch_weaken a8589934600 a8590065672 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590065672 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a8589934600 a8590458888 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590458888 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a8589934600 a8592031752 ((2,2),false) (by decide +kernel) (by decide +kernel) r336)
  · exact Or.inl (branch_weaken a8589934600 a8598323208 ((2,3),false) (by decide +kernel) (by decide +kernel) r335)
  · exact Or.inl (branch_weaken a8589934600 a8623489032 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489032 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a8589934600 a8724152328 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152328 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a8589934600 a9126805512 ((3,2),false) (by decide +kernel) (by decide +kernel) r273)
  · exact Or.inl (branch_weaken a8589934600 a10737418248 ((3,3),false) (by decide +kernel) (by decide +kernel) r246)
  · exact Or.inl (branch_weaken a8589934600 a8589934600 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8589934600 a42949672968 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a42949672968) (by decide +kernel) (transport p5_40123 p4_1023 a522 a42949672968 (by decide +kernel) RUPResearch.KernelBase.r30)))
  · exact Or.inl (branch_weaken a8589934600 a146028888072 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146028888072 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a8589934600 a558345748488 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345748488 a713099315208 (by decide +kernel) r386))

def a2147483680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,3),false)}

def a2147484192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((3,3),false)}

def a2147485728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((3,3),false)}

def a2147491872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((3,3),false)}

def a2147516448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,3),false)}

def a36507222048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,3),false),((4,1),false)}

theorem r470 : RobS (insert first (PHP 5 4)) 3 (↑a2147483680 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2147483680 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147483680 a2147483682 (by decide +kernel) (cube_mono a2147483682 a551911719018 (by decide +kernel) r390))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147483680 a2147483682 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483682 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a2147483680 a2147483688 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483688 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a2147483680 a2147483680 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483680 a2147483808 ((0,3),false) (by decide +kernel) (by decide +kernel) r241)
  · exact Or.inl (branch_weaken a2147483680 a2147484192 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147491842 a2147484192 (by decide +kernel) (by decide +kernel) r369))
  · exact Or.inl (branch_weaken a2147483680 a2147485728 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147491848 a2147485728 (by decide +kernel) (by decide +kernel) r368))
  · exact Or.inl (branch_weaken a2147483680 a2147491872 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147491872 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483680 a2147516448 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516448 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a2147483680 a2147614752 ((2,0),false) (by decide +kernel) (by decide +kernel) r309)
  · exact Or.inl (branch_weaken a2147483680 a2148007968 ((2,1),false) (by decide +kernel) (by decide +kernel) r289)
  · exact Or.inl (branch_weaken a2147483680 a2149580832 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2149580832 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483680 a2155872288 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872288 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a2147483680 a2181038112 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038112 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483680 a2281701408 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701408 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483680 a2684354592 ((3,2),false) (by decide +kernel) (by decide +kernel) r253)
  · exact Or.inl (branch_weaken a2147483680 a2147483680 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483680 a10737418272 ((4,0),false) (by decide +kernel) (by decide +kernel) r240)
  · exact Or.inl (branch_weaken a2147483680 a36507222048 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a36507222048) (by decide +kernel) (transport p5_40312 p4_1230 a2099202 a36507222048 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a2147483680 a139586437152 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586437152 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483680 a551903297568 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297568 a551911719018 (by decide +kernel) r390))

def a2147483656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false)}

def a2147484168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,3),false)}

def a2147485704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,3),false)}

def a2147516424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,3),false)}

def a36507222024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,3),false),((4,1),false)}

theorem r471 : RobS (insert first (PHP 5 4)) 3 (↑a2147483656 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2147483656 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147483656 a2147483658 (by decide +kernel) (cube_mono a2147483658 a551911719018 (by decide +kernel) r390))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147483656 a2147483658 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483658 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a2147483656 a2147483656 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483656 a2147483688 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483688 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a2147483656 a2147483784 ((0,3),false) (by decide +kernel) (by decide +kernel) r242)
  · exact Or.inl (branch_weaken a2147483656 a2147484168 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2147485698 a2147484168 (by decide +kernel) (by decide +kernel) r370))
  · exact Or.inl (branch_weaken a2147483656 a2147485704 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147485704 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483656 a2147491848 ((1,2),false) (by decide +kernel) (by decide +kernel) r368)
  · exact Or.inl (branch_weaken a2147483656 a2147516424 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516424 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a2147483656 a2147614728 ((2,0),false) (by decide +kernel) (by decide +kernel) r281)
  · exact Or.inl (branch_weaken a2147483656 a2148007944 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2148007944 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483656 a2149580808 ((2,2),false) (by decide +kernel) (by decide +kernel) r280)
  · exact Or.inl (branch_weaken a2147483656 a2155872264 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872264 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a2147483656 a2181038088 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038088 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483656 a2281701384 ((3,1),false) (by decide +kernel) (by decide +kernel) r247)
  · exact Or.inl (branch_weaken a2147483656 a2684354568 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684354568 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a2147483656 a2147483656 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483656 a10737418248 ((4,0),false) (by decide +kernel) (by decide +kernel) r246)
  · exact Or.inl (branch_weaken a2147483656 a36507222024 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a36507222024) (by decide +kernel) (transport p5_04312 p4_1302 a524802 a36507222024 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a2147483656 a139586437128 ((4,2),false) (by decide +kernel) (by decide +kernel) r244)
  · exact Or.inl (branch_weaken a2147483656 a551903297544 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297544 a551911719018 (by decide +kernel) r390))

def a2147483650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false)}

def a2147484162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,3),false)}

def a2147516418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,3),false)}

def a36507222018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,3),false),((4,1),false)}

theorem r472 : RobS (insert first (PHP 5 4)) 3 (↑a2147483650 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a2147483650 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2147483650 a2147483658 (by decide +kernel) (cube_mono a2147483658 a551911719018 (by decide +kernel) r390))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2147483650 a2147483650 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483650 a2147483658 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483658 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a2147483650 a2147483682 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147483682 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a2147483650 a2147483778 ((0,3),false) (by decide +kernel) (by decide +kernel) r243)
  · exact Or.inl (branch_weaken a2147483650 a2147484162 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147484162 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a2147483650 a2147485698 ((1,1),false) (by decide +kernel) (by decide +kernel) r370)
  · exact Or.inl (branch_weaken a2147483650 a2147491842 ((1,2),false) (by decide +kernel) (by decide +kernel) r369)
  · exact Or.inl (branch_weaken a2147483650 a2147516418 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147516418 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a2147483650 a2147614722 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a2147614722 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a2147483650 a2148007938 ((2,1),false) (by decide +kernel) (by decide +kernel) r290)
  · exact Or.inl (branch_weaken a2147483650 a2149580802 ((2,2),false) (by decide +kernel) (by decide +kernel) r313)
  · exact Or.inl (branch_weaken a2147483650 a2155872258 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2155872258 a551911719018 (by decide +kernel) r390))
  · exact Or.inl (branch_weaken a2147483650 a2181038082 ((3,0),false) (by decide +kernel) (by decide +kernel) r255)
  · exact Or.inl (branch_weaken a2147483650 a2281701378 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701378 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a2147483650 a2684354562 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684354562 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a2147483650 a2147483650 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2147483650 a10737418242 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10737418242 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a2147483650 a36507222018 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a36507222018) (by decide +kernel) (transport p5_04312 p4_0132 a2099202 a36507222018 (by decide +kernel) RUPResearch.KernelBase.r34)))
  · exact Or.inl (branch_weaken a2147483650 a139586437122 ((4,2),false) (by decide +kernel) (by decide +kernel) r245)
  · exact Or.inl (branch_weaken a2147483650 a551903297538 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551903297538 a551911719018 (by decide +kernel) r390))

def a134217736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false)}

def a134218248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,1),false)}

def a134219784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,1),false)}

def a134225928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,1),false)}

def a134250504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((3,1),false)}

def a34493956104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((4,1),false)}

theorem r473 : RobS (insert first (PHP 5 4)) 3 (↑a134217736 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a134217736 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217736 a134217738 (by decide +kernel) r252)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217736 a134217738 ((0,0),false) (by decide +kernel) (by decide +kernel) r252)
  · exact Or.inl (branch_weaken a134217736 a134217736 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217736 a134217768 ((0,2),false) (by decide +kernel) (by decide +kernel) r251)
  · exact Or.inl (branch_weaken a134217736 a134217864 ((0,3),false) (by decide +kernel) (by decide +kernel) r250)
  · exact Or.inl (branch_weaken a134217736 a134218248 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218248 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10234 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a134219784 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219784 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a134225928 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225928 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10234 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a134250504 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250504 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10234 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a134348808 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348808 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a134742024 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742024 a34494522888 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494522888) (by decide +kernel) (transport p5_10234 p4_0231 a551911719018 a34494522888 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a136314888 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314888 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a142606344 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606344 a34504837128 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34504837128) (by decide +kernel) (transport p5_20134 p4_0231 a551911719018 a34504837128 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217736 a167772168 ((3,0),false) (by decide +kernel) (by decide +kernel) r249)
  · exact Or.inl (branch_weaken a134217736 a134217736 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217736 a671088648 ((3,2),false) (by decide +kernel) (by decide +kernel) r248)
  · exact Or.inl (branch_weaken a134217736 a2281701384 ((3,3),false) (by decide +kernel) (by decide +kernel) r247)
  · exact Or.inl (branch_weaken a134217736 a8724152328 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152328 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a134217736 a34493956104 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34493956104) (by decide +kernel) (transport p5_03412 p4_1023 a131586 a34493956104 (by decide +kernel) RUPResearch.KernelBase.r32)))
  · exact Or.inl (branch_weaken a134217736 a137573171208 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171208 a713099315208 (by decide +kernel) r386))
  · exact Or.inl (branch_weaken a134217736 a549890031624 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031624 a713099315208 (by decide +kernel) r386))

def a536870920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false)}

def a536871432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,2),false)}

def a536872968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,2),false)}

def a536879112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,2),false)}

def a34896609288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,1),false)}

theorem r474 : RobS (insert first (PHP 5 4)) 3 (↑a536870920 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a536870920 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536870920 a536870922 (by decide +kernel) (cube_mono a536870922 a137977929882 (by decide +kernel) r391))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536870920 a536870922 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536870922 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a536870920 a536870920 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870920 a536870952 ((0,2),false) (by decide +kernel) (by decide +kernel) r261)
  · exact Or.inl (branch_weaken a536870920 a536871048 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871048 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a536870920 a536871432 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a536872962 a536871432 (by decide +kernel) (by decide +kernel) r372))
  · exact Or.inl (branch_weaken a536870920 a536872968 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536872968 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a536870920 a536879112 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879112 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a536870920 a536903688 ((1,3),false) (by decide +kernel) (by decide +kernel) r348)
  · exact Or.inl (branch_weaken a536870920 a537001992 ((2,0),false) (by decide +kernel) (by decide +kernel) r283)
  · exact Or.inl (branch_weaken a536870920 a537395208 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395208 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a536870920 a538968072 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968072 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a536870920 a545259528 ((2,3),false) (by decide +kernel) (by decide +kernel) r275)
  · exact Or.inl (branch_weaken a536870920 a570425352 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425352 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a536870920 a671088648 ((3,1),false) (by decide +kernel) (by decide +kernel) r248)
  · exact Or.inl (branch_weaken a536870920 a536870920 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870920 a2684354568 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684354568 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a536870920 a9126805512 ((4,0),false) (by decide +kernel) (by decide +kernel) r273)
  · exact Or.inl (branch_weaken a536870920 a34896609288 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34896609288) (by decide +kernel) (transport p5_04312 p4_1203 a524802 a34896609288 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a536870920 a137975824392 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824392 a137977929882 (by decide +kernel) r391))
  · exact Or.inl (branch_weaken a536870920 a550292684808 ((4,3),false) (by decide +kernel) (by decide +kernel) r265)

def a33554440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false)}

def a33554952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,0),false)}

def a33556488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,0),false)}

def a34393292808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,1),false)}

theorem r475 : RobS (insert first (PHP 5 4)) 3 (↑a33554440 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a33554440 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554440 a33554442 (by decide +kernel) r262)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554440 a33554442 ((0,0),false) (by decide +kernel) (by decide +kernel) r262)
  · exact Or.inl (branch_weaken a33554440 a33554440 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554440 a33554472 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554472 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a33554440 a33554568 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554568 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a33554440 a33554952 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554952 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a33554440 a33556488 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556488 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554440 a33562632 ((1,2),false) (by decide +kernel) (by decide +kernel) r371)
  · exact Or.inl (branch_weaken a33554440 a33587208 ((1,3),false) (by decide +kernel) (by decide +kernel) r349)
  · exact Or.inl (branch_weaken a33554440 a33685512 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685512 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a33554440 a34078728 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078728 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554440 a35651592 ((2,2),false) (by decide +kernel) (by decide +kernel) r282)
  · exact Or.inl (branch_weaken a33554440 a41943048 ((2,3),false) (by decide +kernel) (by decide +kernel) r276)
  · exact Or.inl (branch_weaken a33554440 a33554440 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554440 a167772168 ((3,1),false) (by decide +kernel) (by decide +kernel) r249)
  · exact Or.inl (branch_weaken a33554440 a570425352 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425352 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554440 a2181038088 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2181038088 a37145282568 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a37145282568) (by decide +kernel) (transport p5_30124 p4_0231 a551911719018 a37145282568 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554440 a8623489032 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489032 a8623620777 (by decide +kernel) r392))
  · exact Or.inl (branch_weaken a33554440 a34393292808 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34393292808) (by decide +kernel) (transport p5_04312 p4_1023 a524802 a34393292808 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a33554440 a137472507912 ((4,2),false) (by decide +kernel) (by decide +kernel) r272)
  · exact Or.inl (branch_weaken a33554440 a549789368328 ((4,3),false) (by decide +kernel) (by decide +kernel) r266)

def a134217760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false)}

def a134218272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((3,1),false)}

def a134219808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((3,1),false)}

def a134225952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((3,1),false)}

def a34493956128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((4,1),false)}

theorem r476 : RobS (insert first (PHP 5 4)) 3 (↑a134217760 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a134217760 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217760 a134217762 (by decide +kernel) (cube_mono a134217762 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217760 a134217762 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217762 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217760 a134217768 ((0,1),false) (by decide +kernel) (by decide +kernel) r251)
  · exact Or.inl (branch_weaken a134217760 a134217760 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217760 a134217888 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217888 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217760 a134218272 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134225922 a134218272 (by decide +kernel) (by decide +kernel) r373))
  · exact Or.inl (branch_weaken a134217760 a134219808 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219808 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217760 a134225952 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225952 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217760 a134250528 ((1,3),false) (by decide +kernel) (by decide +kernel) r350)
  · exact Or.inl (branch_weaken a134217760 a134348832 ((2,0),false) (by decide +kernel) (by decide +kernel) r302)
  · exact Or.inl (branch_weaken a134217760 a134742048 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742048 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217760 a136314912 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314912 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217760 a142606368 ((2,3),false) (by decide +kernel) (by decide +kernel) r300)
  · exact Or.inl (branch_weaken a134217760 a167772192 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772192 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217760 a134217760 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217760 a671088672 ((3,2),false) (by decide +kernel) (by decide +kernel) r254)
  · exact Or.inl (branch_weaken a134217760 a2281701408 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701408 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217760 a8724152352 ((4,0),false) (by decide +kernel) (by decide +kernel) r271)
  · exact Or.inl (branch_weaken a134217760 a34493956128 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34493956128) (by decide +kernel) (transport p5_34012 p4_1203 a524802 a34493956128 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a134217760 a137573171232 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171232 a140024750112 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 2 (↑a140024750112) (by decide +kernel) (transport p5_30124 p4_0132 a551911719018 a140024750112 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217760 a549890031648 ((4,3),false) (by decide +kernel) (by decide +kernel) r267)

def a134217730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false)}

def a134218242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,1),false)}

def a134219778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,1),false)}

def a34493956098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,1),false)}

theorem r477 : RobS (insert first (PHP 5 4)) 3 (↑a134217730 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a134217730 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217730 a134217738 (by decide +kernel) r252)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217730 a134217730 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217730 a134217738 ((0,1),false) (by decide +kernel) (by decide +kernel) r252)
  · exact Or.inl (branch_weaken a134217730 a134217762 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217762 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217730 a134217858 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134217858 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217730 a134218242 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218242 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a134217730 a134219778 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219778 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217730 a134225922 ((1,2),false) (by decide +kernel) (by decide +kernel) r373)
  · exact Or.inl (branch_weaken a134217730 a134250498 ((1,3),false) (by decide +kernel) (by decide +kernel) r351)
  · exact Or.inl (branch_weaken a134217730 a134348802 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348802 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a134217730 a134742018 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742018 a34494482598 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34494482598) (by decide +kernel) (transport p5_01234 p4_0231 a551911719018 a34494482598 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a134217730 a136314882 ((2,2),false) (by decide +kernel) (by decide +kernel) r312)
  · exact Or.inl (branch_weaken a134217730 a142606338 ((2,3),false) (by decide +kernel) (by decide +kernel) r306)
  · exact Or.inl (branch_weaken a134217730 a167772162 ((3,0),false) (by decide +kernel) (by decide +kernel) r256)
  · exact Or.inl (branch_weaken a134217730 a134217730 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217730 a671088642 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088642 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a134217730 a2281701378 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701378 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a134217730 a8724152322 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152322 a11425415682 (by decide +kernel) r387))
  · exact Or.inl (branch_weaken a134217730 a34493956098 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34493956098) (by decide +kernel) (transport p5_34012 p4_1023 a524802 a34493956098 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a134217730 a137573171202 ((4,2),false) (by decide +kernel) (by decide +kernel) r274)
  · exact Or.inl (branch_weaken a134217730 a549890031618 ((4,3),false) (by decide +kernel) (by decide +kernel) r268)

def a536870944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,2),false)}

def a536871456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((3,2),false)}

def a536872992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((3,2),false)}

def a536879136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((3,2),false)}

def a536903712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,3),false),((3,2),false)}

def a34896609312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,2),false),((4,1),false)}

theorem r478 : RobS (insert first (PHP 5 4)) 3 (↑a536870944 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a536870944 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536870944 a536870946 (by decide +kernel) r263)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536870944 a536870946 ((0,0),false) (by decide +kernel) (by decide +kernel) r263)
  · exact Or.inl (branch_weaken a536870944 a536870952 ((0,1),false) (by decide +kernel) (by decide +kernel) r261)
  · exact Or.inl (branch_weaken a536870944 a536870944 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870944 a536871072 ((0,3),false) (by decide +kernel) (by decide +kernel) r259)
  · exact Or.inl (branch_weaken a536870944 a536871456 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871456 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a536870944 a536872992 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536872992 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a536870944 a536879136 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879136 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a536870944 a536903712 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903712 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a536870944 a537002016 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002016 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a536870944 a537395232 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395232 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a536870944 a538968096 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968096 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a536870944 a545259552 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259552 a137985925152 (by decide +kernel) r388))
  · exact Or.inl (branch_weaken a536870944 a570425376 ((3,0),false) (by decide +kernel) (by decide +kernel) r257)
  · exact Or.inl (branch_weaken a536870944 a671088672 ((3,1),false) (by decide +kernel) (by decide +kernel) r254)
  · exact Or.inl (branch_weaken a536870944 a536870944 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870944 a2684354592 ((3,3),false) (by decide +kernel) (by decide +kernel) r253)
  · exact Or.inl (branch_weaken a536870944 a9126805536 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805536 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a536870944 a34896609312 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34896609312) (by decide +kernel) (transport p5_03412 p4_2103 a524802 a34896609312 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a536870944 a137975824416 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824416 a137977960992 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977929882 a137977960992 (by decide +kernel) (by decide +kernel) r391)))
  · exact Or.inl (branch_weaken a536870944 a550292684832 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684832 a661963939872 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a661963939872) (by decide +kernel) (transport p5_40123 p4_0132 a551911719018 a661963939872 (by decide +kernel) RUPResearch.KernelBase.r35))))

def a33554434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false)}

def a33554946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,0),false)}

def a33556482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false)}

def a33562626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,0),false)}

def a33587202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,0),false)}

def a34393292802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((4,1),false)}

theorem r479 : RobS (insert first (PHP 5 4)) 3 (↑a33554434 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 2 (↑a33554434 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554434 a33554442 (by decide +kernel) r262)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554434 a33554434 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554434 a33554442 ((0,1),false) (by decide +kernel) (by decide +kernel) r262)
  · exact Or.inl (branch_weaken a33554434 a33554466 ((0,2),false) (by decide +kernel) (by decide +kernel) r264)
  · exact Or.inl (branch_weaken a33554434 a33554562 ((0,3),false) (by decide +kernel) (by decide +kernel) r260)
  · exact Or.inl (branch_weaken a33554434 a33554946 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33554946 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a33554434 a33556482 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556482 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a33554434 a33562626 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562626 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a33554434 a33587202 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587202 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a33554434 a33685506 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685506 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a33554434 a34078722 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078722 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a33554434 a35651586 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651586 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a33554434 a41943042 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943042 a8634565122 (by decide +kernel) r389))
  · exact Or.inl (branch_weaken a33554434 a33554434 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554434 a167772162 ((3,1),false) (by decide +kernel) (by decide +kernel) r256)
  · exact Or.inl (branch_weaken a33554434 a570425346 ((3,2),false) (by decide +kernel) (by decide +kernel) r258)
  · exact Or.inl (branch_weaken a33554434 a2181038082 ((3,3),false) (by decide +kernel) (by decide +kernel) r255)
  · exact Or.inl (branch_weaken a33554434 a8623489026 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489026 a8623663362 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623620777 a8623663362 (by decide +kernel) (by decide +kernel) r392)))
  · exact Or.inl (branch_weaken a33554434 a34393292802 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a34393292802) (by decide +kernel) (transport p5_03412 p4_0123 a524802 a34393292802 (by decide +kernel) RUPResearch.KernelBase.r33)))
  · exact Or.inl (branch_weaken a33554434 a137472507906 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507906 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))
  · exact Or.inl (branch_weaken a33554434 a549789368322 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368322 a725883159042 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 2 (↑a725883159042) (by decide +kernel) (transport p5_40123 p4_1230 a551911719018 a725883159042 (by decide +kernel) RUPResearch.KernelBase.r35))))

#print axioms r479

end RUPResearch.KernelDominance7
