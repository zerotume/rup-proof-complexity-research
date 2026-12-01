import KernelDominance7Node11

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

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

theorem r192 : RobS (insert first (PHP 5 4)) 2 (↑a146030985216 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a146030985216 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a146030985216 a146030985218 (by decide +kernel) (cube_mono a146030985218 a146567864474 (by decide +kernel) r105))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a146030985216 a146030985218 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146030985218 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a146030985216 a146030985224 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146030985224 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a146030985216 a146030985248 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146030985248 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r105)))
  · exact Or.inl (branch_weaken a146030985216 a146030985344 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146030985344 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a146030985216 a146030985728 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146030985728 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r105)))
  · exact Or.inl (branch_weaken a146030985216 a146030987264 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146030987264 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r105)))
  · exact Or.inl (branch_weaken a146030985216 a146030993408 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146030993408 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a146030985216 a146031017984 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146031017984 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r105)))
  · exact Or.inl (branch_weaken a146030985216 a146031116288 ((2,0),false) (by decide +kernel) (by decide +kernel) r11)
  · exact Or.inl (branch_weaken a146030985216 a146031509504 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146031509504 a146073518594 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a146030985216 a146030985216 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146030985216 a146039373824 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146039373824 a146073518594 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a146030985216 a146064539648 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146064539648 a146073518594 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a146030985216 a146165202944 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146165202944 a713101412360 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a146030985216 a146567856128 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146567856128 a146567864474 (by decide +kernel) r105))
  · exact Or.inl (branch_weaken a146030985216 a148178468864 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a148178468864 a457424535680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457424535680) (by decide +kernel) (transport p5_42013 p4_2013 a551911719530 a457424535680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a146030985216 a146030985216 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146030985216 a457424535680 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457424535680) (by decide +kernel) (transport p5_42013 p4_2013 a551911719530 a457424535680 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a146030985216 a146030985216 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146030985216 a713101412360 ((4,3),false) (by decide +kernel) (by decide +kernel) r88)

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

def a584126038016 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((4,1),false),((4,3),false)}

def a584260651016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false),((4,3),false)}

theorem r193 : RobS (insert first (PHP 5 4)) 2 (↑a549766299648 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549766299648 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549766299648 a549766299650 (by decide +kernel) (cube_mono a549766299650 a551913816170 (by decide +kernel) r121))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549766299648 a549766299650 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549766299650 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a549766299648 a549766299656 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549766299656 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a549766299648 a549766299680 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549766299680 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a549766299648 a549766299776 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549766299776 a551913810560 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551913816170 a551913810560 (by decide +kernel) (by decide +kernel) r121)))
  · exact Or.inl (branch_weaken a549766299648 a549766300160 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549766300160 a551913810560 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551913816170 a551913810560 (by decide +kernel) (by decide +kernel) r121)))
  · exact Or.inl (branch_weaken a549766299648 a549766301696 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549766301696 a551913810560 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551913816170 a551913810560 (by decide +kernel) (by decide +kernel) r121)))
  · exact Or.inl (branch_weaken a549766299648 a549766307840 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549766307840 a551913810560 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551913816170 a551913810560 (by decide +kernel) (by decide +kernel) r121)))
  · exact Or.inl (branch_weaken a549766299648 a549766332416 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549766332416 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a549766299648 a584260651016 ((2,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584260651016) (by decide +kernel) (transport p5_24013 p4_3021 a551911719530 a584260651016 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a549766299648 a558390379010 ((2,1),false) (by decide +kernel) (by decide +kernel) r89)
  · exact Or.inl (branch_weaken a549766299648 a549766299648 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549766299648 a549766299648 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549766299648 a549799854080 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549799854080 a558390379010 (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a549766299648 a549900517376 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549900517376 a584260651016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584260651016) (by decide +kernel) (transport p5_24013 p4_3021 a551911719530 a584260651016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549766299648 a550303170560 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550303170560 a551544717440 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551544717440) (by decide +kernel) (transport p5_32014 p4_2013 a551911719530 a551544717440 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549766299648 a551913783296 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551913783296 a551913816170 (by decide +kernel) r121))
  · exact Or.inl (branch_weaken a549766299648 a558356234240 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558356234240 a558390379010 (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a549766299648 a584126038016 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584126038016) (by decide +kernel) (transport p5_42013 p4_3120 a8714 a584126038016 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a549766299648 a687205253120 ((4,2),false) (by decide +kernel) (by decide +kernel) r9)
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

def a171809177600 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((4,1),false),((4,2),false)}

theorem r194 : RobS (insert first (PHP 5 4)) 2 (↑a137449439232 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137449439232 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137449439232 a137449439234 (by decide +kernel) (cube_mono a137449439234 a137986318490 (by decide +kernel) r122))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137449439232 a137449439234 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137449439234 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a137449439232 a137449439240 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137449439240 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a137449439232 a137449439264 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137449439264 a137986349600 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137986318490 a137986349600 (by decide +kernel) (by decide +kernel) r122)))
  · exact Or.inl (branch_weaken a137449439232 a137449439360 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137449439360 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a137449439232 a137449439744 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137449439744 a137986349600 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137986318490 a137986349600 (by decide +kernel) (by decide +kernel) r122)))
  · exact Or.inl (branch_weaken a137449439232 a137449441280 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137449441280 a137986349600 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137986318490 a137986349600 (by decide +kernel) (by decide +kernel) r122)))
  · exact Or.inl (branch_weaken a137449439232 a137449447424 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137449447424 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a137449439232 a137449472000 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137449472000 a137986349600 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137986318490 a137986349600 (by decide +kernel) (by decide +kernel) r122)))
  · exact Or.inl (branch_weaken a137449439232 a171943790600 ((2,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171943790600) (by decide +kernel) (transport p5_24013 p4_2031 a551911719530 a171943790600 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a137449439232 a146073518594 ((2,1),false) (by decide +kernel) (by decide +kernel) r90)
  · exact Or.inl (branch_weaken a137449439232 a137449439232 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137449439232 a137449439232 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137449439232 a137482993664 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137482993664 a146073518594 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a137449439232 a137583656960 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137583656960 a171943790600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171943790600) (by decide +kernel) (transport p5_24013 p4_2031 a551911719530 a171943790600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137449439232 a137986310144 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137986310144 a137986318490 (by decide +kernel) r122))
  · exact Or.inl (branch_weaken a137449439232 a139596922880 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139596922880 a457424535680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457424535680) (by decide +kernel) (transport p5_42013 p4_2013 a551911719530 a457424535680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137449439232 a146039373824 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146039373824 a146073518594 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a137449439232 a171809177600 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171809177600) (by decide +kernel) (transport p5_42013 p4_2130 a8714 a171809177600 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a137449439232 a137449439232 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137449439232 a687205253120 ((4,3),false) (by decide +kernel) (by decide +kernel) r9)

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

def a550301597696 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,2),false),((4,3),false)}

def a584124465152 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((4,1),false),((4,3),false)}

theorem r195 : RobS (insert first (PHP 5 4)) 2 (↑a549764726784 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549764726784 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549764726784 a549764726786 (by decide +kernel) (cube_mono a549764726786 a551912243306 (by decide +kernel) r124))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549764726784 a549764726786 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764726786 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a549764726784 a549764726792 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764726792 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a549764726784 a549764726816 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764726816 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a549764726784 a549764726912 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764726912 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r124)))
  · exact Or.inl (branch_weaken a549764726784 a549764727296 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764727296 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r124)))
  · exact Or.inl (branch_weaken a549764726784 a549764728832 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764728832 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r124)))
  · exact Or.inl (branch_weaken a549764726784 a549764734976 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764734976 a551912237696 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551912243306 a551912237696 (by decide +kernel) (by decide +kernel) r124)))
  · exact Or.inl (branch_weaken a549764726784 a549764759552 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764759552 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a549764726784 a687741739040 ((2,0),false) (by decide +kernel) (by decide +kernel) r76)
  · exact Or.inl (branch_weaken a549764726784 a549764726784 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549764726784 a558390379010 ((2,2),false) (by decide +kernel) (by decide +kernel) r89)
  · exact Or.inl (branch_weaken a549764726784 a549764726784 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549764726784 a549798281216 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549798281216 a558390379010 (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a549764726784 a549898944512 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898944512 a551543144576 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551543144576) (by decide +kernel) (transport p5_32014 p4_1023 a551911719530 a551543144576 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549764726784 a550301597696 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550301597696 a687741739040 (by decide +kernel) r76))
  · exact Or.inl (branch_weaken a549764726784 a551912210432 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551912210432 a551912243306 (by decide +kernel) r124))
  · exact Or.inl (branch_weaken a549764726784 a558354661376 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558354661376 a558390379010 (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a549764726784 a584124465152 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584124465152) (by decide +kernel) (transport p5_24013 p4_1302 a2570 a584124465152 (by decide +kernel) RUPResearch.KernelBase.r7)))
  · exact Or.inl (branch_weaken a549764726784 a687203680256 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203680256 a687741739040 (by decide +kernel) r76))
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

def a139589058560 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,3),false),((4,2),false)}

def a171801313280 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((4,1),false),((4,2),false)}

theorem r196 : RobS (insert first (PHP 5 4)) 2 (↑a137441574912 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137441574912 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137441574912 a137441574914 (by decide +kernel) (cube_mono a137441574914 a137978454170 (by decide +kernel) r125))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137441574912 a137441574914 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441574914 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a137441574912 a137441574920 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441574920 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a137441574912 a137441574944 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441574944 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r125)))
  · exact Or.inl (branch_weaken a137441574912 a137441575040 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441575040 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a137441574912 a137441575424 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441575424 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r125)))
  · exact Or.inl (branch_weaken a137441574912 a137441576960 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441576960 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r125)))
  · exact Or.inl (branch_weaken a137441574912 a137441583104 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441583104 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a137441574912 a137441607680 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441607680 a137978485280 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978454170 a137978485280 (by decide +kernel) (by decide +kernel) r125)))
  · exact Or.inl (branch_weaken a137441574912 a689349230720 ((2,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a137441574912 a137441574912 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137441574912 a137441574912 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137441574912 a146073518594 ((2,3),false) (by decide +kernel) (by decide +kernel) r90)
  · exact Or.inl (branch_weaken a137441574912 a137475129344 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137475129344 a146073518594 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a137441574912 a137575792640 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575792640 a140025274400 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140025274400) (by decide +kernel) (transport p5_32014 p4_1032 a551911719530 a140025274400 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137441574912 a137978445824 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137978445824 a137978454170 (by decide +kernel) r125))
  · exact Or.inl (branch_weaken a137441574912 a139589058560 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139589058560 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137441574912 a146031509504 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146031509504 a146073518594 (by decide +kernel) r90))
  · exact Or.inl (branch_weaken a137441574912 a171801313280 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171801313280) (by decide +kernel) (transport p5_24013 p4_1203 a2570 a171801313280 (by decide +kernel) RUPResearch.KernelBase.r7)))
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

def a549898551296 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,1),false),((4,3),false)}

def a550301204480 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,2),false),((4,3),false)}

def a584124071936 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((4,1),false),((4,3),false)}

theorem r197 : RobS (insert first (PHP 5 4)) 2 (↑a549764333568 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549764333568 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549764333568 a549764333570 (by decide +kernel) (cube_mono a549764333570 a551911850090 (by decide +kernel) r127))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549764333568 a549764333570 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764333570 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a549764333568 a549764333576 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764333576 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a549764333568 a549764333600 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764333600 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a549764333568 a549764333696 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764333696 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r127)))
  · exact Or.inl (branch_weaken a549764333568 a549764334080 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764334080 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r127)))
  · exact Or.inl (branch_weaken a549764333568 a549764335616 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764335616 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r127)))
  · exact Or.inl (branch_weaken a549764333568 a549764341760 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764341760 a551911844480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551911850090 a551911844480 (by decide +kernel) (by decide +kernel) r127)))
  · exact Or.inl (branch_weaken a549764333568 a549764366336 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549764366336 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a549764333568 a549764333568 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549764333568 a687741739040 ((2,1),false) (by decide +kernel) (by decide +kernel) r76)
  · exact Or.inl (branch_weaken a549764333568 a584260651016 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584260651016) (by decide +kernel) (transport p5_24013 p4_3021 a551911719530 a584260651016 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a549764333568 a549764333568 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549764333568 a549797888000 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549797888000 a551542751360 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542751360) (by decide +kernel) (transport p5_32014 p4_0123 a551911719530 a551542751360 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549764333568 a549898551296 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898551296 a584260651016 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584260651016) (by decide +kernel) (transport p5_24013 p4_3021 a551911719530 a584260651016 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549764333568 a550301204480 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550301204480 a687741739040 (by decide +kernel) r76))
  · exact Or.inl (branch_weaken a549764333568 a551911817216 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551911817216 a551911850090 (by decide +kernel) r127))
  · exact Or.inl (branch_weaken a549764333568 a558354268160 ((4,0),false) (by decide +kernel) (by decide +kernel) r10)
  · exact Or.inl (branch_weaken a549764333568 a584124071936 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584124071936) (by decide +kernel) (transport p5_24013 p4_3012 a8714 a584124071936 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a549764333568 a687203287040 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687203287040 a687741739040 (by decide +kernel) r76))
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

def a137575399424 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,1),false),((4,2),false)}

def a139588665344 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,3),false),((4,2),false)}

def a171800920064 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((4,1),false),((4,2),false)}

theorem r198 : RobS (insert first (PHP 5 4)) 2 (↑a137441181696 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137441181696 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137441181696 a137441181698 (by decide +kernel) (cube_mono a137441181698 a137978060954 (by decide +kernel) r128))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137441181696 a137441181698 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441181698 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a137441181696 a137441181704 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441181704 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a137441181696 a137441181728 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441181728 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r128)))
  · exact Or.inl (branch_weaken a137441181696 a137441181824 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441181824 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a137441181696 a137441182208 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441182208 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r128)))
  · exact Or.inl (branch_weaken a137441181696 a137441183744 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441183744 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r128)))
  · exact Or.inl (branch_weaken a137441181696 a137441189888 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441189888 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a137441181696 a137441214464 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137441214464 a137978092064 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137978060954 a137978092064 (by decide +kernel) (by decide +kernel) r128)))
  · exact Or.inl (branch_weaken a137441181696 a137441181696 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137441181696 a689349230720 ((2,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a137441181696 a137441181696 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137441181696 a171943790600 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171943790600) (by decide +kernel) (transport p5_24013 p4_2031 a551911719530 a171943790600 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a137441181696 a137474736128 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137474736128 a140024881184 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024881184) (by decide +kernel) (transport p5_32014 p4_0132 a551911719530 a140024881184 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137441181696 a137575399424 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575399424 a171943790600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171943790600) (by decide +kernel) (transport p5_24013 p4_2031 a551911719530 a171943790600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137441181696 a137978052608 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137978052608 a137978060954 (by decide +kernel) r128))
  · exact Or.inl (branch_weaken a137441181696 a139588665344 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139588665344 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137441181696 a146031116288 ((4,0),false) (by decide +kernel) (by decide +kernel) r11)
  · exact Or.inl (branch_weaken a137441181696 a171800920064 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a171800920064) (by decide +kernel) (transport p5_24013 p4_2013 a8714 a171800920064 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a137441181696 a137441181696 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137441181696 a687196995584 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687196995584 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))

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

theorem r199 : RobS (insert first (PHP 5 4)) 2 (↑a558345879552 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a558345879552 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558345879552 a558345879554 (by decide +kernel) (cube_mono a558345879554 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r110)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a558345879552 a558345879554 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345879554 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r110)))
  · exact Or.inl (branch_weaken a558345879552 a558345879560 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345879560 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a558345879552 a558345879584 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345879584 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a558345879552 a558345879680 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345879680 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a558345879552 a558345880064 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345880064 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a558345879552 a558345881600 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345881600 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r110)))
  · exact Or.inl (branch_weaken a558345879552 a558345887744 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345887744 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r110)))
  · exact Or.inl (branch_weaken a558345879552 a558345912320 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558345912320 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r110)))
  · exact Or.inl (branch_weaken a558345879552 a558345879552 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345879552 a558346403840 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346403840 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345879552 a558347976704 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347976704 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345879552 a558354268160 ((2,3),false) (by decide +kernel) (by decide +kernel) r10)
  · exact Or.inl (branch_weaken a558345879552 a558379433984 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379433984 a558379434665 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a558345879552 a558480097280 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558480097280 a713099446280 (by decide +kernel) r91))
  · exact Or.inl (branch_weaken a558345879552 a558882750464 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882750464 a661964070944 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661964070944) (by decide +kernel) (transport p5_42013 p4_0132 a551911719530 a661964070944 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345879552 a560493363200 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560493363200 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558345879552 a558345879552 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345879552 a661964070944 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661964070944) (by decide +kernel) (transport p5_42013 p4_0132 a551911719530 a661964070944 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a558345879552 a713099446280 ((4,2),false) (by decide +kernel) (by decide +kernel) r91)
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

theorem r200 : RobS (insert first (PHP 5 4)) 2 (↑a146029019136 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a146029019136 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a146029019136 a146029019138 (by decide +kernel) (cube_mono a146029019138 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r111)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a146029019136 a146029019138 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029019138 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r111)))
  · exact Or.inl (branch_weaken a146029019136 a146029019144 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029019144 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a146029019136 a146029019168 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029019168 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a146029019136 a146029019264 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029019264 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a146029019136 a146029019648 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029019648 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a146029019136 a146029021184 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029021184 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r111)))
  · exact Or.inl (branch_weaken a146029019136 a146029027328 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029027328 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r111)))
  · exact Or.inl (branch_weaken a146029019136 a146029051904 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029051904 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r111)))
  · exact Or.inl (branch_weaken a146029019136 a146029019136 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146029019136 a146029543424 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029543424 a146575859744 (by decide +kernel) r77))
  · exact Or.inl (branch_weaken a146029019136 a146031116288 ((2,2),false) (by decide +kernel) (by decide +kernel) r11)
  · exact Or.inl (branch_weaken a146029019136 a146037407744 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146037407744 a146575859744 (by decide +kernel) r77))
  · exact Or.inl (branch_weaken a146029019136 a146062573568 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062573568 a146062574249 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a146029019136 a146163236864 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146163236864 a713099446280 (by decide +kernel) r91))
  · exact Or.inl (branch_weaken a146029019136 a146565890048 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565890048 a146575859744 (by decide +kernel) r77))
  · exact Or.inl (branch_weaken a146029019136 a148176502784 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176502784 a457422569600 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422569600) (by decide +kernel) (transport p5_42013 p4_0123 a551911719530 a457422569600 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a146029019136 a146029019136 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146029019136 a457422569600 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422569600) (by decide +kernel) (transport p5_42013 p4_0123 a551911719530 a457422569600 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a146029019136 a146029019136 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146029019136 a713099446280 ((4,3),false) (by decide +kernel) (by decide +kernel) r91)

def a8598454272 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((4,0),false)}

def a8598454274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,3),false),((4,0),false)}

def a8598454280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,3),false),((4,0),false)}

def a8598454304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,3),false),((4,0),false)}

def a8598454400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((4,0),false)}

def a8598454784 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,3),false),((4,0),false)}

def a8598456320 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,3),false),((4,0),false)}

def a8598462464 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,3),false),((4,0),false)}

def a8598487040 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,3),false),((4,0),false)}

def a42958192640 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((4,0),false),((4,1),false)}

theorem r201 : RobS (insert first (PHP 5 4)) 2 (↑a8598454272 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8598454272 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8598454272 a8598454274 (by decide +kernel) (cube_mono a8598454274 a45793542658 (by decide +kernel) r86))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8598454272 a8598454274 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598454274 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a8598454272 a8598454280 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598454280 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a8598454272 a8598454304 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598454304 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a8598454272 a8598454400 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598454400 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a8598454272 a8598454784 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598454784 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a8598454272 a8598456320 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598456320 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r133)))
  · exact Or.inl (branch_weaken a8598454272 a8598462464 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598462464 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r133)))
  · exact Or.inl (branch_weaken a8598454272 a8598487040 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8598487040 a8632051970 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8632009385 a8632051970 (by decide +kernel) (by decide +kernel) r133)))
  · exact Or.inl (branch_weaken a8598454272 a8598454272 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598454272 a146575859744 ((2,1),false) (by decide +kernel) (by decide +kernel) r77)
  · exact Or.inl (branch_weaken a8598454272 a43094771720 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43094771720) (by decide +kernel) (transport p5_24013 p4_0231 a551911719530 a43094771720 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8598454272 a8598454272 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598454272 a8632008704 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8632008704 a8632009385 (by decide +kernel) r133))
  · exact Or.inl (branch_weaken a8598454272 a8732672000 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8732672000 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a8598454272 a9135325184 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9135325184 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a8598454272 a10745937920 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10745937920 a45793542658 (by decide +kernel) r86))
  · exact Or.inl (branch_weaken a8598454272 a8598454272 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8598454272 a42958192640 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42958192640) (by decide +kernel) (transport p5_42013 p4_0132 a8714 a42958192640 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a8598454272 a146037407744 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146037407744 a146575859744 (by decide +kernel) r77))
  · exact Or.inl (branch_weaken a8598454272 a558354268160 ((4,3),false) (by decide +kernel) (by decide +kernel) r10)

def a8592162816 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((4,0),false)}

def a8592162818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,2),false),((4,0),false)}

def a8592162824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((4,0),false)}

def a8592162848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,2),false),((4,0),false)}

def a8592162944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,2),false),((4,0),false)}

def a8592163328 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,2),false),((4,0),false)}

def a8592164864 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,2),false),((4,0),false)}

def a8592171008 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,2),false),((4,0),false)}

def a8592195584 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,2),false),((4,0),false)}

def a8726380544 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,1),false),((4,0),false)}

def a10739646464 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,3),false),((4,0),false)}

def a42951901184 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((4,0),false),((4,1),false)}

theorem r202 : RobS (insert first (PHP 5 4)) 2 (↑a8592162816 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8592162816 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8592162816 a8592162818 (by decide +kernel) (cube_mono a8592162818 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r134)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8592162816 a8592162818 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592162818 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r134)))
  · exact Or.inl (branch_weaken a8592162816 a8592162824 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592162824 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a8592162816 a8592162848 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592162848 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a8592162816 a8592162944 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592162944 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a8592162816 a8592163328 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592163328 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a8592162816 a8592164864 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592164864 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r134)))
  · exact Or.inl (branch_weaken a8592162816 a8592171008 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592171008 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r134)))
  · exact Or.inl (branch_weaken a8592162816 a8592195584 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8592195584 a8625760514 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8625717929 a8625760514 (by decide +kernel) (by decide +kernel) r134)))
  · exact Or.inl (branch_weaken a8592162816 a8592162816 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592162816 a560500211840 ((2,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8592162816 a8592162816 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592162816 a43094771720 ((2,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43094771720) (by decide +kernel) (transport p5_24013 p4_0231 a551911719530 a43094771720 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8592162816 a8625717248 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8625717248 a8625717929 (by decide +kernel) r134))
  · exact Or.inl (branch_weaken a8592162816 a8726380544 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726380544 a43094771720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a43094771720) (by decide +kernel) (transport p5_24013 p4_0231 a551911719530 a43094771720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8592162816 a9129033728 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9129033728 a661964070944 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661964070944) (by decide +kernel) (transport p5_42013 p4_0132 a551911719530 a661964070944 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8592162816 a10739646464 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10739646464 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8592162816 a8592162816 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8592162816 a42951901184 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42951901184) (by decide +kernel) (transport p5_42013 p4_0123 a8714 a42951901184 (by decide +kernel) RUPResearch.KernelBase.r8)))
  · exact Or.inl (branch_weaken a8592162816 a146031116288 ((4,2),false) (by decide +kernel) (by decide +kernel) r11)
  · exact Or.inl (branch_weaken a8592162816 a558347976704 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558347976704 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a8590589952 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,0),false)}

def a8590589954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590589960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590589984 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590590080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590590464 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590592000 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590598144 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,1),false),((4,0),false)}

def a8590622720 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,1),false),((4,0),false)}

def a9127460864 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,2),false),((4,0),false)}

def a10738073600 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,3),false),((4,0),false)}

def a42950328320 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((4,0),false),((4,1),false)}

theorem r203 : RobS (insert first (PHP 5 4)) 2 (↑a8590589952 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8590589952 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8590589952 a8590589954 (by decide +kernel) (cube_mono a8590589954 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r130)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8590589952 a8590589954 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590589954 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a8590589952 a8590589960 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590589960 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a8590589952 a8590589984 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590589984 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a8590589952 a8590590080 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590590080 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a8590589952 a8590590464 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590590464 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a8590589952 a8590592000 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590592000 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a8590589952 a8590598144 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590598144 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a8590589952 a8590622720 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8590622720 a8624187650 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8624145065 a8624187650 (by decide +kernel) (by decide +kernel) r130)))
  · exact Or.inl (branch_weaken a8590589952 a8590589952 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590589952 a8590589952 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590589952 a560500211840 ((2,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a8590589952 a146575859744 ((2,3),false) (by decide +kernel) (by decide +kernel) r77)
  · exact Or.inl (branch_weaken a8590589952 a8624144384 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8624144384 a8624145065 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a8590589952 a8724807680 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724807680 a713099446280 (by decide +kernel) r91))
  · exact Or.inl (branch_weaken a8590589952 a9127460864 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9127460864 a146575859744 (by decide +kernel) r77))
  · exact Or.inl (branch_weaken a8590589952 a10738073600 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10738073600 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8590589952 a8590589952 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8590589952 a42950328320 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a42950328320) (by decide +kernel) (transport p5_24013 p4_0123 a2570 a42950328320 (by decide +kernel) RUPResearch.KernelBase.r7)))
  · exact Or.inl (branch_weaken a8590589952 a146029543424 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146029543424 a146575859744 (by decide +kernel) r77))
  · exact Or.inl (branch_weaken a8590589952 a558346403840 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558346403840 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a550293209088 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((4,3),false)}

def a550293209096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293209120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293209216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293209600 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293211136 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293217280 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293241856 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,2),false),((4,3),false)}

def a550293340160 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,2),false),((4,3),false)}

def a550326763520 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,2),false),((4,3),false)}

def a558883143680 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((4,0),false),((4,3),false)}

def a584652947456 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((4,1),false),((4,3),false)}

def a661964464160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,1),false),((2,2),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r204 : RobS (insert first (PHP 5 4)) 2 (↑a550293209088 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a550293209088 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a550293209088 a550293209090 (by decide +kernel) r41)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a550293209088 a550293209090 ((0,0),false) (by decide +kernel) (by decide +kernel) r41)
  · exact Or.inl (branch_weaken a550293209088 a550293209096 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a550293209096 a586901096456 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a586901096456) (by decide +kernel) (transport p5_34012 p4_3021 a551911719530 a586901096456 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550293209088 a550293209120 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550293209120 a687741739040 (by decide +kernel) r76))
  · exact Or.inl (branch_weaken a550293209088 a550293209216 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550293209216 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550293209088 a550293209600 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a550293209090 a550293209600 (by decide +kernel) (by decide +kernel) r41))
  · exact Or.inl (branch_weaken a550293209088 a550293211136 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a550293211136 a586901096456 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a586901096456) (by decide +kernel) (transport p5_34102 p4_3021 a551911719530 a586901096456 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550293209088 a550293217280 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550293217280 a687741739040 (by decide +kernel) r76))
  · exact Or.inl (branch_weaken a550293209088 a550293241856 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550293241856 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23104 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550293209088 a550293340160 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a550293340160 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550293209088 a550293209088 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550293209088 a550295306240 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550295306240 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550293209088 a550301597696 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550301597696 a687741739040 (by decide +kernel) r76))
  · exact Or.inl (branch_weaken a550293209088 a550326763520 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a550326763520 a551543144576 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551543144576) (by decide +kernel) (transport p5_32014 p4_1023 a551911719530 a551543144576 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550293209088 a550427426816 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a550427426816 a551543144576 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551543144576) (by decide +kernel) (transport p5_32014 p4_1023 a551911719530 a551543144576 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550293209088 a550293209088 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550293209088 a552440692736 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440692736 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550293209088 a558883143680 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558883143680 a661964464160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a661964464160) (by decide +kernel) (transport p5_42013 p4_1032 a551911719530 a661964464160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550293209088 a584652947456 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584652947456) (by decide +kernel) (transport p5_42301 p4_1320 a2097674 a584652947456 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a550293209088 a687732162560 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687732162560 a687741739040 (by decide +kernel) r76))
  · exact Or.inl (branch_weaken a550293209088 a550293209088 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a549789892608 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,3),false)}

def a549789892610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,0),false),((4,3),false)}

def a549789892616 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,0),false),((4,3),false)}

def a549789892736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((4,3),false)}

def a549789893120 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,0),false),((4,3),false)}

def a549789894656 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,0),false),((4,3),false)}

def a549789900800 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,0),false),((4,3),false)}

def a549789925376 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,0),false),((4,3),false)}

def a549791989760 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,0),false),((4,3),false)}

def a584149630976 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,1),false),((4,3),false)}

def a687228846080 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,2),false),((4,3),false)}

def a725883683330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r205 : RobS (insert first (PHP 5 4)) 2 (↑a549789892608 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549789892608 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549789892608 a549789892610 (by decide +kernel) (cube_mono a549789892610 a558390379010 (by decide +kernel) r89))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549789892608 a549789892610 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789892610 a558390379010 (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a549789892608 a549789892616 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789892616 a586901096456 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a586901096456) (by decide +kernel) (transport p5_34012 p4_3021 a551911719530 a586901096456 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789892608 a549789892640 ((0,2),false) (by decide +kernel) (by decide +kernel) r40)
  · exact Or.inl (branch_weaken a549789892608 a549789892736 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789892736 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789892608 a549789893120 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789893120 a558390379010 (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a549789892608 a549789894656 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789894656 a586901096456 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a586901096456) (by decide +kernel) (transport p5_34102 p4_3021 a551911719530 a586901096456 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789892608 a549789900800 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a549789892640 a549789900800 (by decide +kernel) (by decide +kernel) r40))
  · exact Or.inl (branch_weaken a549789892608 a549789925376 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789925376 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23104 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789892608 a549790023680 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549790023680 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789892608 a549789892608 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789892608 a549791989760 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549791989760 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789892608 a549798281216 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549798281216 a558390379010 (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a549789892608 a549789892608 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549789892608 a549924110336 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549924110336 a551543144576 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551543144576) (by decide +kernel) (transport p5_32014 p4_1023 a551911719530 a551543144576 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789892608 a550326763520 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550326763520 a551543144576 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551543144576) (by decide +kernel) (transport p5_32014 p4_1023 a551911719530 a551543144576 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789892608 a551937376256 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551937376256 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789892608 a558379827200 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379827200 a558390379010 (by decide +kernel) r89))
  · exact Or.inl (branch_weaken a549789892608 a584149630976 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a584149630976) (by decide +kernel) (transport p5_42301 p4_1302 a2097674 a584149630976 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a549789892608 a687228846080 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687228846080 a725883683330 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a725883683330) (by decide +kernel) (transport p5_42013 p4_1230 a551911719530 a725883683330 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549789892608 a549789892608 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a10739515392 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,3),false),((4,0),false)}

def a10739515394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739515424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739515520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739515904 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739517440 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739523584 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false),((3,3),false),((4,0),false)}

def a10739548160 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false),((3,3),false),((4,0),false)}

def a10740039680 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,2),false),((3,3),false),((4,0),false)}

def a10873733120 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((3,3),false),((4,0),false)}

def a45099253760 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,3),false),((4,0),false),((4,1),false)}

theorem r206 : RobS (insert first (PHP 5 4)) 2 (↑a10739515392 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a10739515392 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10739515392 a10739515394 (by decide +kernel) (cube_mono a10739515394 a10782048770 (by decide +kernel) r83))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10739515392 a10739515394 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10739515394 a10782048770 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a10739515392 a10739515400 ((0,1),false) (by decide +kernel) (by decide +kernel) r36)
  · exact Or.inl (branch_weaken a10739515392 a10739515424 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10739515424 a148614684704 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10739515392 a10739515520 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10739515520 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10739515392 a10739515904 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10739515904 a10782048770 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a10739515392 a10739517440 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10739515400 a10739517440 (by decide +kernel) (by decide +kernel) r36))
  · exact Or.inl (branch_weaken a10739515392 a10739523584 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10739523584 a148614684704 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34102 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10739515392 a10739548160 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10739548160 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24103 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10739515392 a10739646464 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10739646464 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10739515392 a10740039680 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10740039680 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10739515392 a10739515392 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10739515392 a10747904000 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10747904000 a10782048770 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a10739515392 a10773069824 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10773069824 a10782048770 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a10739515392 a10873733120 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10873733120 a11427512834 (by decide +kernel) r81))
  · exact Or.inl (branch_weaken a10739515392 a11276386304 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a11276386304 a11427512834 (by decide +kernel) r81))
  · exact Or.inl (branch_weaken a10739515392 a10739515392 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10739515392 a10739515392 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10739515392 a45099253760 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a45099253760) (by decide +kernel) (transport p5_42301 p4_0123 a8396810 a45099253760 (by decide +kernel) RUPResearch.KernelBase.r17)))
  · exact Or.inl (branch_weaken a10739515392 a148178468864 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a148178468864 a457424535680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457424535680) (by decide +kernel) (transport p5_42013 p4_2013 a551911719530 a457424535680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10739515392 a560495329280 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a560495329280 a560500211840 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a560500211840) (by decide +kernel) (transport p5_24013 p4_0123 a551911719530 a560500211840 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a139586961408 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,2),false)}

def a139586961416 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586961440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586961536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586961920 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586963456 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586969600 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false),((3,3),false),((4,2),false)}

def a139586994176 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((3,3),false),((4,2),false)}

def a139587092480 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,3),false),((4,2),false)}

def a139620515840 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,3),false),((4,2),false)}

def a148176896000 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,0),false),((4,2),false)}

def a173946699776 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,3),false),((4,1),false),((4,2),false)}

def a457422962816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((2,3),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r207 : RobS (insert first (PHP 5 4)) 2 (↑a139586961408 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a139586961408 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a139586961408 a139586961410 (by decide +kernel) r42)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a139586961408 a139586961410 ((0,0),false) (by decide +kernel) (by decide +kernel) r42)
  · exact Or.inl (branch_weaken a139586961408 a139586961416 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586961416 a174584236040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a174584236040) (by decide +kernel) (transport p5_34012 p4_2031 a551911719530 a174584236040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586961408 a139586961440 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586961440 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a139586961408 a139586961536 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586961536 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586961408 a139586961920 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a139586961410 a139586961920 (by decide +kernel) (by decide +kernel) r42))
  · exact Or.inl (branch_weaken a139586961408 a139586963456 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586963456 a174584236040 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a174584236040) (by decide +kernel) (transport p5_34102 p4_2031 a551911719530 a174584236040 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586961408 a139586969600 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586969600 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a139586961408 a139586994176 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139586994176 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24103 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586961408 a139587092480 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139587092480 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a139586961408 a139586961408 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961408 a139589058560 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a139589058560 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586961408 a139595350016 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139595350016 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a139586961408 a139620515840 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a139620515840 a140025274400 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140025274400) (by decide +kernel) (transport p5_32014 p4_1032 a551911719530 a140025274400 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586961408 a139721179136 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a139721179136 a140025274400 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140025274400) (by decide +kernel) (transport p5_32014 p4_1032 a551911719530 a140025274400 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586961408 a140123832320 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123832320 a174493147168 (by decide +kernel) r87))
  · exact Or.inl (branch_weaken a139586961408 a139586961408 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961408 a148176896000 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a148176896000 a457422962816 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a457422962816) (by decide +kernel) (transport p5_42013 p4_1023 a551911719530 a457422962816 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a139586961408 a173946699776 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 1 (↑a173946699776) (by decide +kernel) (transport p5_42301 p4_1230 a2097674 a173946699776 (by decide +kernel) RUPResearch.KernelBase.r16)))
  · exact Or.inl (branch_weaken a139586961408 a139586961408 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a139586961408 a689342775296 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a689342775296 a689349230720 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a689349230720) (by decide +kernel) (transport p5_24013 p4_2013 a551911719530 a689349230720 (by decide +kernel) RUPResearch.KernelBase.r24))))

#print axioms r207

end RUPResearch.KernelDominance7
