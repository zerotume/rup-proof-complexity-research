import KernelDominance6Node14

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a171800788992 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((4,1),false),((4,2),false)}

def a171800788994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((4,1),false),((4,2),false)}

def a171800789000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,1),false),((4,2),false)}

def a171800789024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((4,1),false),((4,2),false)}

def a171800789120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((4,1),false),((4,2),false)}

def a171800789504 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((4,1),false),((4,2),false)}

def a171800791040 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((4,1),false),((4,2),false)}

def a171800797184 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((4,1),false),((4,2),false)}

def a171800821760 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((4,1),false),((4,2),false)}

def a171800920064 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((4,1),false),((4,2),false)}

def a171809177600 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((4,1),false),((4,2),false)}

def a171834343424 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((4,1),false),((4,2),false)}

def a173948272640 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a457424535680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,2),false),((2,3),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r240 : RobS (insert first (PHP 5 4)) 2 (↑a171800788992 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a171800788992 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a171800788992 a171800788994 (by decide +kernel) (cube_mono a171800788994 a172337668250 (by decide +kernel) r130))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a171800788992 a171800788994 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a171800788994 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a171800788992 a171800789000 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171800789000 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a171800788992 a171800789024 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171800789024 a172337699360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a172337668250 a172337699360 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a171800788992 a171800789120 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a171800789120 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a171800788992 a171800789504 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a171800789504 a172337699360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a172337668250 a172337699360 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a171800788992 a171800791040 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171800791040 a172337699360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a172337668250 a172337699360 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a171800788992 a171800797184 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171800797184 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a171800788992 a171800821760 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a171800821760 a172337699360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a172337668250 a172337699360 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a171800788992 a171800920064 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a171800920064 a171943790600 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a171800788992 a171801313280 ((2,1),false) (by decide +kernel) (by decide +kernel) r9)
  · exact Or.inl (branch_weaken a171800788992 a171800788992 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171800788992 a171809177600 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a171809177600 a171943790600 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a171800788992 a171834343424 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a171834343424 a725885256194 (by decide +kernel) r93))
  · exact Or.inl (branch_weaken a171800788992 a171935006720 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171935006720 a171943790600 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a171800788992 a172337659904 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a172337659904 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a171800788992 a173948272640 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a173948272640 a457424535680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457424535680) (by decide +kernel) (transport p5_42013 p4_2013 a551911719530 a457424535680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a171800788992 a457424535680 ((4,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457424535680) (by decide +kernel) (transport p5_42013 p4_2013 a551911719530 a457424535680 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a171800788992 a171800788992 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171800788992 a171800788992 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171800788992 a725885256194 ((4,3),false) (by decide +kernel) (by decide +kernel) r93)

def a146030985216 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((4,0),false),((4,2),false)}

def a146030985218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((4,0),false),((4,2),false)}

def a146030985224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((4,0),false),((4,2),false)}

def a146030985248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((4,0),false),((4,2),false)}

def a146030985344 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((4,0),false),((4,2),false)}

def a146030985728 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((4,0),false),((4,2),false)}

def a146030987264 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((4,0),false),((4,2),false)}

def a146030993408 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((4,0),false),((4,2),false)}

def a146031017984 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((4,0),false),((4,2),false)}

def a146031509504 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((4,0),false),((4,2),false)}

def a146039373824 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((4,0),false),((4,2),false)}

def a146165202944 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((4,0),false),((4,2),false)}

def a148178468864 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,3),false),((4,0),false),((4,2),false)}

theorem r241 : RobS (insert first (PHP 5 4)) 2 (↑a146030985216 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a146030985216 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a146030985216 a146030985218 (by decide +kernel) (cube_mono a146030985218 a146567864474 (by decide +kernel) r131))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a146030985216 a146030985218 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146030985218 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a146030985216 a146030985224 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146030985224 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a146030985216 a146030985248 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146030985248 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r131)))
  · exact Or.inl (branch_weaken a146030985216 a146030985344 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146030985344 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a146030985216 a146030985728 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146030985728 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r131)))
  · exact Or.inl (branch_weaken a146030985216 a146030987264 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146030987264 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r131)))
  · exact Or.inl (branch_weaken a146030985216 a146030993408 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146030993408 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a146030985216 a146031017984 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146031017984 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r131)))
  · exact Or.inl (branch_weaken a146030985216 a146031116288 ((2,0),false) (by decide +kernel) (by decide +kernel) r10)
  · exact Or.inl (branch_weaken a146030985216 a146031509504 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146031509504 a146073518594 (by decide +kernel) r97))
  · exact Or.inl (branch_weaken a146030985216 a146030985216 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146030985216 a146039373824 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146039373824 a146073518594 (by decide +kernel) r97))
  · exact Or.inl (branch_weaken a146030985216 a146064539648 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146064539648 a146073518594 (by decide +kernel) r97))
  · exact Or.inl (branch_weaken a146030985216 a146165202944 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146165202944 a713101412360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713101412360) (by decide +kernel) (transport p5_42013 p4_2031 a551911719530 a713101412360 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a146030985216 a146567856128 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146567856128 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a146030985216 a148178468864 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a148178468864 a457424535680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457424535680) (by decide +kernel) (transport p5_42013 p4_2013 a551911719530 a457424535680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a146030985216 a146030985216 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146030985216 a457424535680 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457424535680) (by decide +kernel) (transport p5_42013 p4_2013 a551911719530 a457424535680 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a146030985216 a146030985216 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146030985216 a713101412360 ((4,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713101412360) (by decide +kernel) (transport p5_42013 p4_2031 a551911719530 a713101412360 (by decide +kernel) RUPResearch.KernelBase.r24)))

def a549766299648 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((4,3),false)}

def a549766299650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((2,3),false),((4,3),false)}

def a549766299656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((4,3),false)}

def a549766299680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((2,3),false),((4,3),false)}

def a549766299776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((2,3),false),((4,3),false)}

def a549766300160 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((2,3),false),((4,3),false)}

def a549766301696 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((2,3),false),((4,3),false)}

def a549766307840 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((2,3),false),((4,3),false)}

def a549766332416 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((2,3),false),((4,3),false)}

def a549799854080 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,0),false),((4,3),false)}

def a549900517376 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,1),false),((4,3),false)}

def a550303170560 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,2),false),((4,3),false)}

def a551544717440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551913783296 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,3),false),((4,3),false)}

def a551913810560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,2),false),((2,3),false),((3,3),false),((4,3),false)}

theorem r242 : RobS (insert first (PHP 5 4)) 2 (↑a549766299648 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549766299648 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549766299648 a549766299650 (by decide +kernel) (cube_mono a549766299650 a551913816170 (by decide +kernel) r157))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549766299648 a549766299650 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549766299650 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a549766299648 a549766299656 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549766299656 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a549766299648 a549766299680 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549766299680 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a549766299648 a549766299776 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549766299776 a551913810560 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551913816170 a551913810560 (by decide +kernel) (by decide +kernel) r157)))
  · exact Or.inl (branch_weaken a549766299648 a549766300160 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549766300160 a551913810560 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551913816170 a551913810560 (by decide +kernel) (by decide +kernel) r157)))
  · exact Or.inl (branch_weaken a549766299648 a549766301696 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549766301696 a551913810560 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551913816170 a551913810560 (by decide +kernel) (by decide +kernel) r157)))
  · exact Or.inl (branch_weaken a549766299648 a549766307840 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549766307840 a551913810560 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551913816170 a551913810560 (by decide +kernel) (by decide +kernel) r157)))
  · exact Or.inl (branch_weaken a549766299648 a549766332416 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549766332416 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a549766299648 a584260651016 ((2,0),false) (by decide +kernel) (by decide +kernel) r94)
  · exact Or.inl (branch_weaken a549766299648 a558390379010 ((2,1),false) (by decide +kernel) (by decide +kernel) r96)
  · exact Or.inl (branch_weaken a549766299648 a549766299648 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549766299648 a549766299648 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549766299648 a549799854080 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549799854080 a558390379010 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a549766299648 a549900517376 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549900517376 a584260651016 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a549766299648 a550303170560 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550303170560 a551544717440 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551544717440) (by decide +kernel) (transport p5_32014 p4_2013 a551911719530 a551544717440 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549766299648 a551913783296 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551913783296 a551913816170 (by decide +kernel) r157))
  · exact Or.inl (branch_weaken a549766299648 a558356234240 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558356234240 a558390379010 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a549766299648 a584126038016 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584126038016 a584260651016 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a549766299648 a687205253120 ((4,2),false) (by decide +kernel) (by decide +kernel) r6)
  · exact Or.inl (branch_weaken a549766299648 a549766299648 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137449439232 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((4,2),false)}

def a137449439234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((2,3),false),((4,2),false)}

def a137449439240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((4,2),false)}

def a137449439264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((2,3),false),((4,2),false)}

def a137449439360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((2,3),false),((4,2),false)}

def a137449439744 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((2,3),false),((4,2),false)}

def a137449441280 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((2,3),false),((4,2),false)}

def a137449447424 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((2,3),false),((4,2),false)}

def a137449472000 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((2,3),false),((4,2),false)}

def a137986310144 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,2),false),((4,2),false)}

def a137986349600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,2),false),((2,3),false),((3,2),false),((4,2),false)}

def a139596922880 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,3),false),((4,2),false)}

theorem r243 : RobS (insert first (PHP 5 4)) 2 (↑a137449439232 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137449439232 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137449439232 a137449439234 (by decide +kernel) (cube_mono a137449439234 a137986318490 (by decide +kernel) r158))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137449439232 a137449439234 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137449439234 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a137449439232 a137449439240 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137449439240 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a137449439232 a137449439264 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137449439264 a137986349600 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137986318490 a137986349600 (by decide +kernel) (by decide +kernel) r158)))
  · exact Or.inl (branch_weaken a137449439232 a137449439360 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137449439360 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a137449439232 a137449439744 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137449439744 a137986349600 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137986318490 a137986349600 (by decide +kernel) (by decide +kernel) r158)))
  · exact Or.inl (branch_weaken a137449439232 a137449441280 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137449441280 a137986349600 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137986318490 a137986349600 (by decide +kernel) (by decide +kernel) r158)))
  · exact Or.inl (branch_weaken a137449439232 a137449447424 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137449447424 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a137449439232 a137449472000 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137449472000 a137986349600 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137986318490 a137986349600 (by decide +kernel) (by decide +kernel) r158)))
  · exact Or.inl (branch_weaken a137449439232 a171943790600 ((2,0),false) (by decide +kernel) (by decide +kernel) r95)
  · exact Or.inl (branch_weaken a137449439232 a146073518594 ((2,1),false) (by decide +kernel) (by decide +kernel) r97)
  · exact Or.inl (branch_weaken a137449439232 a137449439232 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137449439232 a137449439232 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137449439232 a137482993664 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137482993664 a146073518594 (by decide +kernel) r97))
  · exact Or.inl (branch_weaken a137449439232 a137583656960 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137583656960 a171943790600 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a137449439232 a137986310144 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137986310144 a137986318490 (by decide +kernel) r158))
  · exact Or.inl (branch_weaken a137449439232 a139596922880 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139596922880 a457424535680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457424535680) (by decide +kernel) (transport p5_42013 p4_2013 a551911719530 a457424535680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137449439232 a146039373824 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146039373824 a146073518594 (by decide +kernel) r97))
  · exact Or.inl (branch_weaken a137449439232 a171809177600 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171809177600 a171943790600 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a137449439232 a137449439232 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137449439232 a687205253120 ((4,3),false) (by decide +kernel) (by decide +kernel) r6)

def a549764726784 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((4,3),false)}

def a549764726786 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false),((4,3),false)}

def a549764726792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,3),false),((4,3),false)}

def a549764726816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,3),false),((4,3),false)}

def a549764726912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((4,3),false)}

def a549764727296 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,3),false),((4,3),false)}

def a549764728832 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,3),false),((4,3),false)}

def a549764734976 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,3),false),((4,3),false)}

def a549764759552 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,3),false),((4,3),false)}

def a549798281216 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,0),false),((4,3),false)}

def a549898944512 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,1),false),((4,3),false)}

def a550301597696 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,2),false),((4,3),false)}

def a551543144576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551912210432 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,3),false),((4,3),false)}

def a551912237696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,1),false),((2,3),false),((3,3),false),((4,3),false)}

theorem r244 : RobS (insert first (PHP 5 4)) 2 (↑a549764726784 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549764726784 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549764726784 a549764726786 (by decide +kernel) (cube_mono a549764726786 a551912243306 (by decide +kernel) r160))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549764726784 a549764726786 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764726786 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a549764726784 a549764726792 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764726792 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a549764726784 a549764726816 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764726816 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a549764726784 a549764726912 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764726912 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r160)))
  · exact Or.inl (branch_weaken a549764726784 a549764727296 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764727296 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r160)))
  · exact Or.inl (branch_weaken a549764726784 a549764728832 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764728832 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r160)))
  · exact Or.inl (branch_weaken a549764726784 a549764734976 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764734976 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r160)))
  · exact Or.inl (branch_weaken a549764726784 a549764759552 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764759552 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a549764726784 a687741739040 ((2,0),false) (by decide +kernel) (by decide +kernel) r86)
  · exact Or.inl (branch_weaken a549764726784 a549764726784 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549764726784 a558390379010 ((2,2),false) (by decide +kernel) (by decide +kernel) r96)
  · exact Or.inl (branch_weaken a549764726784 a549764726784 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549764726784 a549798281216 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549798281216 a558390379010 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a549764726784 a549898944512 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898944512 a551543144576 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551543144576) (by decide +kernel) (transport p5_32014 p4_1023 a551911719530 a551543144576 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549764726784 a550301597696 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550301597696 a687741739040 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a549764726784 a551912210432 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551912210432 a551912243306 (by decide +kernel) r160))
  · exact Or.inl (branch_weaken a549764726784 a558354661376 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354661376 a558390379010 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a549764726784 a584124465152 ((4,1),false) (by decide +kernel) (by decide +kernel) r7)
  · exact Or.inl (branch_weaken a549764726784 a687203680256 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203680256 a687741739040 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a549764726784 a549764726784 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137441574912 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((4,2),false)}

def a137441574914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,2),false),((4,2),false)}

def a137441574920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((4,2),false)}

def a137441574944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,2),false),((4,2),false)}

def a137441575040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false),((4,2),false)}

def a137441575424 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,2),false),((4,2),false)}

def a137441576960 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,2),false),((4,2),false)}

def a137441583104 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,2),false),((4,2),false)}

def a137441607680 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,2),false),((4,2),false)}

def a137475129344 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,0),false),((4,2),false)}

def a137575792640 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,1),false),((4,2),false)}

def a137978445824 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,2),false),((4,2),false)}

def a137978485280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,1),false),((2,2),false),((3,2),false),((4,2),false)}

def a139589058560 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,3),false),((4,2),false)}

def a140025274400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

theorem r245 : RobS (insert first (PHP 5 4)) 2 (↑a137441574912 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137441574912 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137441574912 a137441574914 (by decide +kernel) (cube_mono a137441574914 a137978454170 (by decide +kernel) r161))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137441574912 a137441574914 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441574914 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a137441574912 a137441574920 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441574920 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a137441574912 a137441574944 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441574944 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r161)))
  · exact Or.inl (branch_weaken a137441574912 a137441575040 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441575040 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a137441574912 a137441575424 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441575424 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r161)))
  · exact Or.inl (branch_weaken a137441574912 a137441576960 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441576960 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r161)))
  · exact Or.inl (branch_weaken a137441574912 a137441583104 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441583104 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a137441574912 a137441607680 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441607680 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r161)))
  · exact Or.inl (branch_weaken a137441574912 a689349230720 ((2,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a137441574912 a137441574912 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137441574912 a137441574912 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137441574912 a146073518594 ((2,3),false) (by decide +kernel) (by decide +kernel) r97)
  · exact Or.inl (branch_weaken a137441574912 a137475129344 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137475129344 a146073518594 (by decide +kernel) r97))
  · exact Or.inl (branch_weaken a137441574912 a137575792640 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575792640 a140025274400 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140025274400) (by decide +kernel) (transport p5_32014 p4_1032 a551911719530 a140025274400 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137441574912 a137978445824 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137978445824 a137978454170 (by decide +kernel) r161))
  · exact Or.inl (branch_weaken a137441574912 a139589058560 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139589058560 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137441574912 a146031509504 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146031509504 a146073518594 (by decide +kernel) r97))
  · exact Or.inl (branch_weaken a137441574912 a171801313280 ((4,1),false) (by decide +kernel) (by decide +kernel) r9)
  · exact Or.inl (branch_weaken a137441574912 a137441574912 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137441574912 a687197388800 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687197388800 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a549764333568 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((4,3),false)}

def a549764333570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((4,3),false)}

def a549764333576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((4,3),false)}

def a549764333600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,3),false),((4,3),false)}

def a549764333696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((4,3),false)}

def a549764334080 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,3),false),((4,3),false)}

def a549764335616 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,3),false),((4,3),false)}

def a549764341760 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,3),false),((4,3),false)}

def a549764366336 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,3),false),((4,3),false)}

def a549797888000 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false),((4,3),false)}

def a549898551296 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,1),false),((4,3),false)}

def a550301204480 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,2),false),((4,3),false)}

def a551542751360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def a551911817216 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,3),false),((4,3),false)}

def a551911844480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,0),false),((2,3),false),((3,3),false),((4,3),false)}

theorem r246 : RobS (insert first (PHP 5 4)) 2 (↑a549764333568 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549764333568 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549764333568 a549764333570 (by decide +kernel) (cube_mono a549764333570 a551911850090 (by decide +kernel) r163))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549764333568 a549764333570 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764333570 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a549764333568 a549764333576 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764333576 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a549764333568 a549764333600 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764333600 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a549764333568 a549764333696 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764333696 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r163)))
  · exact Or.inl (branch_weaken a549764333568 a549764334080 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764334080 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r163)))
  · exact Or.inl (branch_weaken a549764333568 a549764335616 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764335616 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r163)))
  · exact Or.inl (branch_weaken a549764333568 a549764341760 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764341760 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r163)))
  · exact Or.inl (branch_weaken a549764333568 a549764366336 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764366336 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a549764333568 a549764333568 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549764333568 a687741739040 ((2,1),false) (by decide +kernel) (by decide +kernel) r86)
  · exact Or.inl (branch_weaken a549764333568 a584260651016 ((2,2),false) (by decide +kernel) (by decide +kernel) r94)
  · exact Or.inl (branch_weaken a549764333568 a549764333568 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549764333568 a549797888000 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549797888000 a551542751360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549764333568 a549898551296 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898551296 a584260651016 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a549764333568 a550301204480 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550301204480 a687741739040 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a549764333568 a551911817216 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551911817216 a551911850090 (by decide +kernel) r163))
  · exact Or.inl (branch_weaken a549764333568 a558354268160 ((4,0),false) (by decide +kernel) (by decide +kernel) r8)
  · exact Or.inl (branch_weaken a549764333568 a584124071936 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584124071936 a584260651016 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a549764333568 a687203287040 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203287040 a687741739040 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a549764333568 a549764333568 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137441181696 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((4,2),false)}

def a137441181698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,2),false),((4,2),false)}

def a137441181704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((4,2),false)}

def a137441181728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,2),false),((4,2),false)}

def a137441181824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,2),false),((4,2),false)}

def a137441182208 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,2),false),((4,2),false)}

def a137441183744 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,2),false),((4,2),false)}

def a137441189888 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,2),false),((4,2),false)}

def a137441214464 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,2),false),((4,2),false)}

def a137474736128 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,0),false),((4,2),false)}

def a137575399424 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,1),false),((4,2),false)}

def a137978052608 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,2),false),((4,2),false)}

def a137978092064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,0),false),((2,2),false),((3,2),false),((4,2),false)}

def a139588665344 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,3),false),((4,2),false)}

def a140024881184 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false)}

theorem r247 : RobS (insert first (PHP 5 4)) 2 (↑a137441181696 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137441181696 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137441181696 a137441181698 (by decide +kernel) (cube_mono a137441181698 a137978060954 (by decide +kernel) r164))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137441181696 a137441181698 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441181698 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a137441181696 a137441181704 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441181704 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a137441181696 a137441181728 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441181728 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r164)))
  · exact Or.inl (branch_weaken a137441181696 a137441181824 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441181824 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a137441181696 a137441182208 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441182208 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r164)))
  · exact Or.inl (branch_weaken a137441181696 a137441183744 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441183744 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r164)))
  · exact Or.inl (branch_weaken a137441181696 a137441189888 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441189888 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a137441181696 a137441214464 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441214464 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r164)))
  · exact Or.inl (branch_weaken a137441181696 a137441181696 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137441181696 a689349230720 ((2,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a137441181696 a137441181696 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137441181696 a171943790600 ((2,3),false) (by decide +kernel) (by decide +kernel) r95)
  · exact Or.inl (branch_weaken a137441181696 a137474736128 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137474736128 a140024881184 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024881184) (by decide +kernel) (transport p5_32014 p4_0132 a551911719530 a140024881184 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137441181696 a137575399424 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575399424 a171943790600 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a137441181696 a137978052608 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137978052608 a137978060954 (by decide +kernel) r164))
  · exact Or.inl (branch_weaken a137441181696 a139588665344 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139588665344 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137441181696 a146031116288 ((4,0),false) (by decide +kernel) (by decide +kernel) r10)
  · exact Or.inl (branch_weaken a137441181696 a171800920064 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171800920064 a171943790600 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a137441181696 a137441181696 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137441181696 a687196995584 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196995584 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a584116076544 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,1),false),((4,3),false)}

def a584116076546 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,1),false),((4,3),false)}

def a584116076552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((4,1),false),((4,3),false)}

def a584116076576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((4,1),false),((4,3),false)}

def a584116076672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,1),false),((4,3),false)}

def a584116077056 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((4,1),false),((4,3),false)}

def a584116078592 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((4,1),false),((4,3),false)}

def a584116084736 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((4,1),false),((4,3),false)}

def a584116109312 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((4,1),false),((4,3),false)}

def a584116207616 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,1),false),((4,3),false)}

def a584118173696 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((4,1),false),((4,3),false)}

def a584149630976 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,1),false),((4,3),false)}

def a584652947456 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((4,1),false),((4,3),false)}

def a661964464160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,1),false),((2,2),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r248 : RobS (insert first (PHP 5 4)) 2 (↑a584116076544 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a584116076544 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a584116076544 a584116076546 (by decide +kernel) (cube_mono a584116076546 a584250296486 (by decide +kernel) r136))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a584116076544 a584116076546 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a584116076546 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a584116076544 a584116076552 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584116076552 a584250336776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a584250296486 a584250336776 (by decide +kernel) (by decide +kernel) r136)))
  · exact Or.inl (branch_weaken a584116076544 a584116076576 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a584116076576 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a584116076544 a584116076672 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584116076672 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a584116076544 a584116077056 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a584116077056 a584250336776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a584250296486 a584250336776 (by decide +kernel) (by decide +kernel) r136)))
  · exact Or.inl (branch_weaken a584116076544 a584116078592 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584116078592 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a584116076544 a584116084736 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a584116084736 a584250336776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a584250296486 a584250336776 (by decide +kernel) (by decide +kernel) r136)))
  · exact Or.inl (branch_weaken a584116076544 a584116109312 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584116109312 a584250336776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a584250296486 a584250336776 (by decide +kernel) (by decide +kernel) r136)))
  · exact Or.inl (branch_weaken a584116076544 a584116207616 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a584116207616 a586270015616 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24013 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a584116076544 a584116076544 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584116076544 a584118173696 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a584118173696 a586270015616 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24013 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a584116076544 a584124465152 ((2,3),false) (by decide +kernel) (by decide +kernel) r7)
  · exact Or.inl (branch_weaken a584116076544 a584149630976 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a584149630976 a725883683330 (by decide +kernel) r98))
  · exact Or.inl (branch_weaken a584116076544 a584250294272 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584250294272 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a584116076544 a584652947456 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a584652947456 a661964464160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661964464160) (by decide +kernel) (transport p5_42013 p4_1032 a551911719530 a661964464160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a584116076544 a586263560192 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a586263560192 a586270015616 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a586270015616) (by decide +kernel) (transport p5_24013 p4_1023 a551911719530 a586270015616 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a584116076544 a661964464160 ((4,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661964464160) (by decide +kernel) (transport p5_42013 p4_1032 a551911719530 a661964464160 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a584116076544 a584116076544 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584116076544 a725883683330 ((4,2),false) (by decide +kernel) (by decide +kernel) r98)
  · exact Or.inl (branch_weaken a584116076544 a584116076544 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a171799216128 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,1),false),((4,2),false)}

def a171799216130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,1),false),((4,2),false)}

def a171799216136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((4,1),false),((4,2),false)}

def a171799216160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((4,1),false),((4,2),false)}

def a171799216256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,1),false),((4,2),false)}

def a171799216640 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((4,1),false),((4,2),false)}

def a171799218176 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((4,1),false),((4,2),false)}

def a171799224320 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((4,1),false),((4,2),false)}

def a171799248896 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((4,1),false),((4,2),false)}

def a171799347200 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,1),false),((4,2),false)}

def a171807604736 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((4,1),false),((4,2),false)}

def a171832770560 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,1),false),((4,2),false)}

def a173946699776 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,1),false),((4,2),false)}

def a457422962816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((2,3),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r249 : RobS (insert first (PHP 5 4)) 2 (↑a171799216128 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a171799216128 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a171799216128 a171799216130 (by decide +kernel) (cube_mono a171799216130 a171933436070 (by decide +kernel) r138))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a171799216128 a171799216130 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a171799216130 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a171799216128 a171799216136 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171799216136 a171933476360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a171933436070 a171933476360 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a171799216128 a171799216160 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171799216160 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a171799216128 a171799216256 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a171799216256 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a171799216128 a171799216640 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a171799216640 a171933476360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a171933436070 a171933476360 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a171799216128 a171799218176 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171799218176 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a171799216128 a171799224320 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171799224320 a171933476360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a171933436070 a171933476360 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a171799216128 a171799248896 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a171799248896 a171933476360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a171933436070 a171933476360 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a171799216128 a171799347200 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a171799347200 a172345663520 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a171799216128 a171799216128 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171799216128 a171801313280 ((2,2),false) (by decide +kernel) (by decide +kernel) r9)
  · exact Or.inl (branch_weaken a171799216128 a171807604736 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a171807604736 a172345663520 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a171799216128 a171832770560 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a171832770560 a725883683330 (by decide +kernel) r98))
  · exact Or.inl (branch_weaken a171799216128 a171933433856 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171933433856 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a171799216128 a172336087040 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a172336087040 a172345663520 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a171799216128 a173946699776 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a173946699776 a457422962816 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422962816) (by decide +kernel) (transport p5_42013 p4_1023 a551911719530 a457422962816 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a171799216128 a457422962816 ((4,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422962816) (by decide +kernel) (transport p5_42013 p4_1023 a551911719530 a457422962816 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a171799216128 a171799216128 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171799216128 a171799216128 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171799216128 a725883683330 ((4,3),false) (by decide +kernel) (by decide +kernel) r98)

def a558345879552 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,0),false),((4,3),false)}

def a558345879554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((4,0),false),((4,3),false)}

def a558345879560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,0),false),((4,3),false)}

def a558345879584 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((4,0),false),((4,3),false)}

def a558345879680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((4,0),false),((4,3),false)}

def a558345880064 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((4,0),false),((4,3),false)}

def a558345881600 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((4,0),false),((4,3),false)}

def a558345887744 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((4,0),false),((4,3),false)}

def a558345912320 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((4,0),false),((4,3),false)}

def a558346403840 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,0),false),((4,3),false)}

def a558347976704 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((4,0),false),((4,3),false)}

def a558480097280 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,0),false),((4,3),false)}

def a558882750464 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false),((4,0),false),((4,3),false)}

def a661964070944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,2),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

def a713099446280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r250 : RobS (insert first (PHP 5 4)) 2 (↑a558345879552 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a558345879552 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558345879552 a558345879554 (by decide +kernel) (cube_mono a558345879554 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r139)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a558345879552 a558345879554 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345879554 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a558345879552 a558345879560 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345879560 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a558345879552 a558345879584 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345879584 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a558345879552 a558345879680 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345879680 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a558345879552 a558345880064 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345880064 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a558345879552 a558345881600 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345881600 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a558345879552 a558345887744 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345887744 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a558345879552 a558345912320 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345912320 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a558345879552 a558345879552 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345879552 a558346403840 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346403840 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345879552 a558347976704 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347976704 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345879552 a558354268160 ((2,3),false) (by decide +kernel) (by decide +kernel) r8)
  · exact Or.inl (branch_weaken a558345879552 a558379433984 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379433984 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a558345879552 a558480097280 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558480097280 a713099446280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099446280) (by decide +kernel) (transport p5_42013 p4_0231 a551911719530 a713099446280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345879552 a558882750464 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882750464 a661964070944 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661964070944) (by decide +kernel) (transport p5_42013 p4_0132 a551911719530 a661964070944 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345879552 a560493363200 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493363200 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345879552 a558345879552 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345879552 a661964070944 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661964070944) (by decide +kernel) (transport p5_42013 p4_0132 a551911719530 a661964070944 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a558345879552 a713099446280 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099446280) (by decide +kernel) (transport p5_42013 p4_0231 a551911719530 a713099446280 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a558345879552 a558345879552 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a146029019136 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,0),false),((4,2),false)}

def a146029019138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((4,0),false),((4,2),false)}

def a146029019144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,0),false),((4,2),false)}

def a146029019168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((4,0),false),((4,2),false)}

def a146029019264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((4,0),false),((4,2),false)}

def a146029019648 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((4,0),false),((4,2),false)}

def a146029021184 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((4,0),false),((4,2),false)}

def a146029027328 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((4,0),false),((4,2),false)}

def a146029051904 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((4,0),false),((4,2),false)}

def a146029543424 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,0),false),((4,2),false)}

def a146037407744 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((4,0),false),((4,2),false)}

def a146163236864 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,0),false),((4,2),false)}

def a148176502784 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false),((4,0),false),((4,2),false)}

def a457422569600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,3),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r251 : RobS (insert first (PHP 5 4)) 2 (↑a146029019136 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a146029019136 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a146029019136 a146029019138 (by decide +kernel) (cube_mono a146029019138 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r140)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a146029019136 a146029019138 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029019138 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a146029019136 a146029019144 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029019144 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a146029019136 a146029019168 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029019168 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a146029019136 a146029019264 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029019264 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a146029019136 a146029019648 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029019648 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a146029019136 a146029021184 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029021184 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a146029019136 a146029027328 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029027328 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a146029019136 a146029051904 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029051904 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a146029019136 a146029019136 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146029019136 a146029543424 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029543424 a146575859744 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a146029019136 a146031116288 ((2,2),false) (by decide +kernel) (by decide +kernel) r10)
  · exact Or.inl (branch_weaken a146029019136 a146037407744 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146037407744 a146575859744 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a146029019136 a146062573568 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062573568 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a146029019136 a146163236864 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146163236864 a713099446280 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099446280) (by decide +kernel) (transport p5_42013 p4_0231 a551911719530 a713099446280 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a146029019136 a146565890048 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565890048 a146575859744 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a146029019136 a148176502784 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176502784 a457422569600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422569600) (by decide +kernel) (transport p5_42013 p4_0123 a551911719530 a457422569600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a146029019136 a146029019136 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146029019136 a457422569600 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422569600) (by decide +kernel) (transport p5_42013 p4_0123 a551911719530 a457422569600 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a146029019136 a146029019136 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146029019136 a713099446280 ((4,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099446280) (by decide +kernel) (transport p5_42013 p4_0231 a551911719530 a713099446280 (by decide +kernel) RUPResearch.KernelBase.r24)))

def a42950197248 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,0),false),((4,1),false)}

def a42950197250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((4,0),false),((4,1),false)}

def a42950197256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((4,0),false),((4,1),false)}

def a42950197280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((4,0),false),((4,1),false)}

def a42950197376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((4,0),false),((4,1),false)}

def a42950197760 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((4,0),false),((4,1),false)}

def a42950199296 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((4,0),false),((4,1),false)}

def a42950205440 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((4,0),false),((4,1),false)}

def a42950230016 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((4,0),false),((4,1),false)}

def a42952294400 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((4,0),false),((4,1),false)}

def a42958585856 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((4,0),false),((4,1),false)}

def a43487068160 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((4,0),false),((4,1),false)}

def a45097680896 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,0),false),((4,1),false)}

theorem r252 : RobS (insert first (PHP 5 4)) 2 (↑a42950197248 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a42950197248 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a42950197248 a42950197250 (by decide +kernel) (cube_mono a42950197250 a43084417190 (by decide +kernel) r142))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a42950197248 a42950197250 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42950197250 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a42950197248 a42950197256 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42950197256 a43084457480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a43084417190 a43084457480 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a42950197248 a42950197280 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42950197280 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a42950197248 a42950197376 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42950197376 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a42950197248 a42950197760 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42950197760 a43084457480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a43084417190 a43084457480 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a42950197248 a42950199296 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42950199296 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a42950197248 a42950205440 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42950205440 a43084457480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a43084417190 a43084457480 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a42950197248 a42950230016 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42950230016 a43084457480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a43084417190 a43084457480 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a42950197248 a42950328320 ((2,0),false) (by decide +kernel) (by decide +kernel) r11)
  · exact Or.inl (branch_weaken a42950197248 a42950197248 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42950197248 a42952294400 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42952294400 a42994303490 (by decide +kernel) r100))
  · exact Or.inl (branch_weaken a42950197248 a42958585856 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42958585856 a42994303490 (by decide +kernel) r100))
  · exact Or.inl (branch_weaken a42950197248 a42983751680 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983751680 a42994303490 (by decide +kernel) r100))
  · exact Or.inl (branch_weaken a42950197248 a43084414976 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a43084414976 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a42950197248 a43487068160 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a43487068160 a661964464160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661964464160) (by decide +kernel) (transport p5_42013 p4_1032 a551911719530 a661964464160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a42950197248 a45097680896 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a45097680896 a457422962816 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422962816) (by decide +kernel) (transport p5_42013 p4_1023 a551911719530 a457422962816 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a42950197248 a42950197248 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42950197248 a42950197248 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42950197248 a457422962816 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422962816) (by decide +kernel) (transport p5_42013 p4_1023 a551911719530 a457422962816 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a42950197248 a661964464160 ((4,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661964464160) (by decide +kernel) (transport p5_42013 p4_1032 a551911719530 a661964464160 (by decide +kernel) RUPResearch.KernelBase.r24)))

def a42949804032 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,0),false),((4,1),false)}

def a42949804034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((4,0),false),((4,1),false)}

def a42949804040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((4,0),false),((4,1),false)}

def a42949804064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((4,0),false),((4,1),false)}

def a42949804160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((4,0),false),((4,1),false)}

def a42949804544 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((4,0),false),((4,1),false)}

def a42949806080 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((4,0),false),((4,1),false)}

def a42949812224 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((4,0),false),((4,1),false)}

def a42949836800 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((4,0),false),((4,1),false)}

def a42951901184 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((4,0),false),((4,1),false)}

def a42958192640 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((4,0),false),((4,1),false)}

def a43486674944 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false),((4,0),false),((4,1),false)}

def a45097287680 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,3),false),((4,0),false),((4,1),false)}

theorem r253 : RobS (insert first (PHP 5 4)) 2 (↑a42949804032 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a42949804032 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a42949804032 a42949804034 (by decide +kernel) (cube_mono a42949804034 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a42983359145 a42983401730 (by decide +kernel) (by decide +kernel) r143)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a42949804032 a42949804034 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949804034 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a42983359145 a42983401730 (by decide +kernel) (by decide +kernel) r143)))
  · exact Or.inl (branch_weaken a42949804032 a42949804040 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949804040 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a42949804032 a42949804064 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949804064 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a42949804032 a42949804160 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949804160 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a42949804032 a42949804544 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949804544 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a42949804032 a42949806080 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949806080 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a42983359145 a42983401730 (by decide +kernel) (by decide +kernel) r143)))
  · exact Or.inl (branch_weaken a42949804032 a42949812224 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949812224 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a42983359145 a42983401730 (by decide +kernel) (by decide +kernel) r143)))
  · exact Or.inl (branch_weaken a42949804032 a42949836800 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42949836800 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a42983359145 a42983401730 (by decide +kernel) (by decide +kernel) r143)))
  · exact Or.inl (branch_weaken a42949804032 a42949804032 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42949804032 a42950328320 ((2,1),false) (by decide +kernel) (by decide +kernel) r11)
  · exact Or.inl (branch_weaken a42949804032 a42951901184 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42951901184 a43094771720 (by decide +kernel) r99))
  · exact Or.inl (branch_weaken a42949804032 a42958192640 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42958192640 a43094771720 (by decide +kernel) r99))
  · exact Or.inl (branch_weaken a42949804032 a42983358464 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983358464 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a42949804032 a43084021760 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a43084021760 a43094771720 (by decide +kernel) r99))
  · exact Or.inl (branch_weaken a42949804032 a43486674944 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a43486674944 a661964070944 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661964070944) (by decide +kernel) (transport p5_42013 p4_0132 a551911719530 a661964070944 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a42949804032 a45097287680 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a45097287680 a457422569600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422569600) (by decide +kernel) (transport p5_42013 p4_0123 a551911719530 a457422569600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a42949804032 a42949804032 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42949804032 a42949804032 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42949804032 a457422569600 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422569600) (by decide +kernel) (transport p5_42013 p4_0123 a551911719530 a457422569600 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a42949804032 a661964070944 ((4,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661964070944) (by decide +kernel) (transport p5_42013 p4_0132 a551911719530 a661964070944 (by decide +kernel) RUPResearch.KernelBase.r24)))

def a34368651264 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((4,1),false)}

def a34368651266 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((2,3),false),((4,1),false)}

def a34368651272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,3),false),((4,1),false)}

def a34368651296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((2,3),false),((4,1),false)}

def a34368651392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((4,1),false)}

def a34368651776 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((2,3),false),((4,1),false)}

def a34368653312 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,3),false),((4,1),false)}

def a34368659456 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((2,3),false),((4,1),false)}

def a34368684032 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,3),false),((4,1),false)}

def a34502868992 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,1),false),((4,1),false)}

def a34502911496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((2,3),false),((3,1),false),((4,1),false)}

def a36516134912 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,3),false),((4,1),false)}

theorem r254 : RobS (insert first (PHP 5 4)) 2 (↑a34368651264 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34368651264 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34368651264 a34368651266 (by decide +kernel) (cube_mono a34368651266 a34502871206 (by decide +kernel) r185))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34368651264 a34368651266 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368651266 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a34368651264 a34368651272 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368651272 a34502911496 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34502871206 a34502911496 (by decide +kernel) (by decide +kernel) r185)))
  · exact Or.inl (branch_weaken a34368651264 a34368651296 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368651296 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a34368651264 a34368651392 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368651392 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a34368651264 a34368651776 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368651776 a34502911496 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34502871206 a34502911496 (by decide +kernel) (by decide +kernel) r185)))
  · exact Or.inl (branch_weaken a34368651264 a34368653312 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368653312 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a34368651264 a34368659456 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368659456 a34502911496 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34502871206 a34502911496 (by decide +kernel) (by decide +kernel) r185)))
  · exact Or.inl (branch_weaken a34368651264 a34368684032 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34368684032 a34502911496 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34502871206 a34502911496 (by decide +kernel) (by decide +kernel) r185)))
  · exact Or.inl (branch_weaken a34368651264 a172345663520 ((2,0),false) (by decide +kernel) (by decide +kernel) r87)
  · exact Or.inl (branch_weaken a34368651264 a34368651264 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34368651264 a42994303490 ((2,2),false) (by decide +kernel) (by decide +kernel) r100)
  · exact Or.inl (branch_weaken a34368651264 a34368651264 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34368651264 a34402205696 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34402205696 a42994303490 (by decide +kernel) r100))
  · exact Or.inl (branch_weaken a34368651264 a34502868992 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34502868992 a34502871206 (by decide +kernel) r185))
  · exact Or.inl (branch_weaken a34368651264 a34905522176 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34905522176 a172345663520 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a34368651264 a36516134912 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36516134912 a457422962816 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422962816) (by decide +kernel) (transport p5_42013 p4_1023 a551911719530 a457422962816 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34368651264 a42958585856 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42958585856 a42994303490 (by decide +kernel) r100))
  · exact Or.inl (branch_weaken a34368651264 a34368651264 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34368651264 a171807604736 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171807604736 a172345663520 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a34368651264 a584124465152 ((4,3),false) (by decide +kernel) (by decide +kernel) r7)

def a8598454272 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((4,0),false)}

def a8598454274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((4,0),false)}

def a8598454280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((4,0),false)}

def a8598454304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,3),false),((4,0),false)}

def a8598454400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((4,0),false)}

def a8598454784 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,3),false),((4,0),false)}

def a8598456320 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,3),false),((4,0),false)}

def a8598462464 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,3),false),((4,0),false)}

def a8598487040 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,3),false),((4,0),false)}

def a8632008704 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,0),false),((4,0),false)}

def a8632051970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((4,0),false)}

def a10745937920 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,3),false),((4,0),false)}

theorem r255 : RobS (insert first (PHP 5 4)) 2 (↑a8598454272 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8598454272 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8598454272 a8598454274 (by decide +kernel) (cube_mono a8598454274 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r186)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8598454272 a8598454274 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598454274 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r186)))
  · exact Or.inl (branch_weaken a8598454272 a8598454280 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598454280 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a8598454272 a8598454304 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598454304 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a8598454272 a8598454400 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598454400 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a8598454272 a8598454784 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598454784 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a8598454272 a8598456320 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598456320 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r186)))
  · exact Or.inl (branch_weaken a8598454272 a8598462464 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598462464 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r186)))
  · exact Or.inl (branch_weaken a8598454272 a8598487040 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598487040 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r186)))
  · exact Or.inl (branch_weaken a8598454272 a8598454272 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598454272 a146575859744 ((2,1),false) (by decide +kernel) (by decide +kernel) r88)
  · exact Or.inl (branch_weaken a8598454272 a43094771720 ((2,2),false) (by decide +kernel) (by decide +kernel) r99)
  · exact Or.inl (branch_weaken a8598454272 a8598454272 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598454272 a8632008704 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8632008704 a8632009385 (by decide +kernel) r186))
  · exact Or.inl (branch_weaken a8598454272 a8732672000 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8732672000 a43094771720 (by decide +kernel) r99))
  · exact Or.inl (branch_weaken a8598454272 a9135325184 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9135325184 a146575859744 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a8598454272 a10745937920 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10745937920 a457422569600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457422569600) (by decide +kernel) (transport p5_42013 p4_0123 a551911719530 a457422569600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8598454272 a8598454272 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598454272 a42958192640 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42958192640 a43094771720 (by decide +kernel) r99))
  · exact Or.inl (branch_weaken a8598454272 a146037407744 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146037407744 a146575859744 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a8598454272 a558354268160 ((4,3),false) (by decide +kernel) (by decide +kernel) r8)

#print axioms r255

end RUPResearch.KernelDominance6
