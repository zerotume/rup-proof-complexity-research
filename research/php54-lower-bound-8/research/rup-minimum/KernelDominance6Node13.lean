import KernelDominance6Node12

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a146565758976 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((4,0),false),((4,2),false)}

def a146565758978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a146565758984 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,0),false),((4,2),false)}

def a146565759008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,2),false),((4,0),false),((4,2),false)}

def a146565759104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((4,0),false),((4,2),false)}

def a146565759488 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a146565761024 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,2),false),((4,0),false),((4,2),false)}

def a146565767168 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,2),false),((4,0),false),((4,2),false)}

def a146565791744 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,2),false),((4,0),false),((4,2),false)}

def a146565890048 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a146566283264 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((4,0),false),((4,2),false)}

def a146567856128 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,2),false),((4,0),false),((4,2),false)}

def a146567895584 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,2),false),((3,2),false),((4,0),false),((4,2),false)}

def a146574147584 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false),((4,0),false),((4,2),false)}

def a146699976704 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,2),false),((4,0),false),((4,2),false)}

def a148713242624 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

theorem r208 : RobS (insert first (PHP 5 4)) 2 (↑a146565758976 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a146565758976 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a146565758976 a146565758978 (by decide +kernel) (cube_mono a146565758978 a146567864474 (by decide +kernel) r131))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a146565758976 a146565758978 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565758978 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a146565758976 a146565758984 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565758984 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a146565758976 a146565759008 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565759008 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r131)))
  · exact Or.inl (branch_weaken a146565758976 a146565759104 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565759104 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a146565758976 a146565759488 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565759488 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r131)))
  · exact Or.inl (branch_weaken a146565758976 a146565761024 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565761024 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r131)))
  · exact Or.inl (branch_weaken a146565758976 a146565767168 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565767168 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a146565758976 a146565791744 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565791744 a146567895584 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146567864474 a146567895584 (by decide +kernel) (by decide +kernel) r131)))
  · exact Or.inl (branch_weaken a146565758976 a146565890048 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565890048 a146575859744 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a146565758976 a146566283264 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146566283264 a146575859744 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a146565758976 a146567856128 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146567856128 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a146565758976 a146574147584 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146574147584 a146575859744 (by decide +kernel) r88))
  · exact Or.inl (branch_weaken a146565758976 a146599313408 ((3,0),false) (by decide +kernel) (by decide +kernel) r4)
  · exact Or.inl (branch_weaken a146565758976 a146699976704 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146699976704 a148864369154 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a146565758976 a146565758976 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146565758976 a148713242624 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a148713242624 a148864369154 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a146565758976 a146565758976 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146565758976 a457959309440 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457959309440) (by decide +kernel) (transport p5_43012 p4_2013 a551911719530 a457959309440 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a146565758976 a146565758976 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146565758976 a713636186120 ((4,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713636186120) (by decide +kernel) (transport p5_43012 p4_2031 a551911719530 a713636186120 (by decide +kernel) RUPResearch.KernelBase.r24)))

def a552440168448 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((3,3),false),((4,3),false)}

def a552440168450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((3,3),false),((4,3),false)}

def a552440168456 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((3,3),false),((4,3),false)}

def a552440168480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,2),false),((3,3),false),((4,3),false)}

def a552440168576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((3,3),false),((4,3),false)}

def a552440168960 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,2),false),((3,3),false),((4,3),false)}

def a552440170496 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,2),false),((3,3),false),((4,3),false)}

def a552440176640 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,2),false),((3,3),false),((4,3),false)}

def a552440201216 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,2),false),((3,3),false),((4,3),false)}

def a552440299520 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false),((3,3),false),((4,3),false)}

def a552440692736 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((3,3),false),((4,3),false)}

def a552442265600 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,2),false),((3,3),false),((4,3),false)}

def a552447148160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,2),false),((3,3),false),((4,3),false)}

def a552448557056 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false),((3,3),false),((4,3),false)}

def a552448584320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,3),false),((3,2),false),((3,3),false),((4,3),false)}

theorem r209 : RobS (insert first (PHP 5 4)) 2 (↑a552440168448 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a552440168448 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a552440168448 a552440168450 (by decide +kernel) (cube_mono a552440168450 a552448589930 (by decide +kernel) r116))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a552440168448 a552440168450 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440168450 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a552440168448 a552440168456 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440168456 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a552440168448 a552440168480 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440168480 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a552440168448 a552440168576 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440168576 a552448584320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552448589930 a552448584320 (by decide +kernel) (by decide +kernel) r116)))
  · exact Or.inl (branch_weaken a552440168448 a552440168960 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440168960 a552448584320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552448589930 a552448584320 (by decide +kernel) (by decide +kernel) r116)))
  · exact Or.inl (branch_weaken a552440168448 a552440170496 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440170496 a552448584320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552448589930 a552448584320 (by decide +kernel) (by decide +kernel) r116)))
  · exact Or.inl (branch_weaken a552440168448 a552440176640 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440176640 a552448584320 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552448589930 a552448584320 (by decide +kernel) (by decide +kernel) r116)))
  · exact Or.inl (branch_weaken a552440168448 a552440201216 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440201216 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a552440168448 a552440299520 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440299520 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a552440168448 a552440692736 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440692736 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a552440168448 a552442265600 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a552442265600 a552447148160 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552447148160) (by decide +kernel) (transport p5_23014 p4_2013 a551911719530 a552447148160 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a552440168448 a552448557056 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552448557056 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a552440168448 a586901096456 ((3,0),false) (by decide +kernel) (by decide +kernel) r78)
  · exact Or.inl (branch_weaken a552440168448 a561181229570 ((3,1),false) (by decide +kernel) (by decide +kernel) r81)
  · exact Or.inl (branch_weaken a552440168448 a552440168448 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552440168448 a552440168448 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552440168448 a561030103040 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a561030103040 a561181229570 (by decide +kernel) r81))
  · exact Or.inl (branch_weaken a552440168448 a586799906816 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a586799906816 a586901096456 (by decide +kernel) r78))
  · exact Or.inl (branch_weaken a552440168448 a689879121920 ((4,2),false) (by decide +kernel) (by decide +kernel) r0)
  · exact Or.inl (branch_weaken a552440168448 a552440168448 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a140123308032 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((3,3),false),((4,2),false)}

def a140123308034 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((3,3),false),((4,2),false)}

def a140123308040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((3,3),false),((4,2),false)}

def a140123308064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,2),false),((3,3),false),((4,2),false)}

def a140123308160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,2),false),((3,3),false),((4,2),false)}

def a140123308544 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,2),false),((3,3),false),((4,2),false)}

def a140123310080 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,2),false),((3,3),false),((4,2),false)}

def a140123316224 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,2),false),((3,3),false),((4,2),false)}

def a140123340800 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,2),false),((3,3),false),((4,2),false)}

def a140123439104 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,2),false),((3,3),false),((4,2),false)}

def a140123832320 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,2),false),((3,3),false),((4,2),false)}

def a140125405184 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,2),false),((3,3),false),((4,2),false)}

def a140125444640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,2),false),((3,2),false),((3,3),false),((4,2),false)}

def a140131696640 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,2),false),((3,3),false),((4,2),false)}

theorem r210 : RobS (insert first (PHP 5 4)) 2 (↑a140123308032 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a140123308032 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a140123308032 a140123308034 (by decide +kernel) (cube_mono a140123308034 a140125413530 (by decide +kernel) r135))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a140123308032 a140123308034 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123308034 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a140123308032 a140123308040 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123308040 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a140123308032 a140123308064 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123308064 a140125444640 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a140125413530 a140125444640 (by decide +kernel) (by decide +kernel) r135)))
  · exact Or.inl (branch_weaken a140123308032 a140123308160 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123308160 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a140123308032 a140123308544 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123308544 a140125444640 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a140125413530 a140125444640 (by decide +kernel) (by decide +kernel) r135)))
  · exact Or.inl (branch_weaken a140123308032 a140123310080 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123310080 a140125444640 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a140125413530 a140125444640 (by decide +kernel) (by decide +kernel) r135)))
  · exact Or.inl (branch_weaken a140123308032 a140123316224 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123316224 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a140123308032 a140123340800 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123340800 a140125444640 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a140125413530 a140125444640 (by decide +kernel) (by decide +kernel) r135)))
  · exact Or.inl (branch_weaken a140123308032 a140123439104 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123439104 a140133408800 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a140123308032 a140123832320 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a140123832320 a140133408800 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a140123308032 a140125405184 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a140125405184 a140125413530 (by decide +kernel) r135))
  · exact Or.inl (branch_weaken a140123308032 a140131696640 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a140131696640 a140133408800 (by decide +kernel) r92))
  · exact Or.inl (branch_weaken a140123308032 a174584236040 ((3,0),false) (by decide +kernel) (by decide +kernel) r80)
  · exact Or.inl (branch_weaken a140123308032 a148864369154 ((3,1),false) (by decide +kernel) (by decide +kernel) r84)
  · exact Or.inl (branch_weaken a140123308032 a140123308032 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140123308032 a140123308032 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140123308032 a148713242624 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a148713242624 a148864369154 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a140123308032 a174483046400 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a174483046400 a174584236040 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a140123308032 a140123308032 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140123308032 a689879121920 ((4,3),false) (by decide +kernel) (by decide +kernel) r0)

def a552037515264 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false),((4,3),false)}

def a552037515266 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,3),false),((4,3),false)}

def a552037515272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,3),false),((4,3),false)}

def a552037515296 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((3,3),false),((4,3),false)}

def a552037515392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552037515776 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((3,3),false),((4,3),false)}

def a552037517312 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((3,3),false),((4,3),false)}

def a552037523456 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((3,3),false),((4,3),false)}

def a552037548032 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552037646336 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,3),false),((4,3),false)}

def a552038039552 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,3),false),((4,3),false)}

def a552039612416 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((3,3),false),((4,3),false)}

def a552044494976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,1),false),((3,3),false),((4,3),false)}

def a552045903872 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

def a552045931136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,3),false),((3,1),false),((3,3),false),((4,3),false)}

theorem r211 : RobS (insert first (PHP 5 4)) 2 (↑a552037515264 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a552037515264 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a552037515264 a552037515266 (by decide +kernel) (cube_mono a552037515266 a552045936746 (by decide +kernel) r117))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a552037515264 a552037515266 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037515266 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a552037515264 a552037515272 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037515272 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a552037515264 a552037515296 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037515296 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a552037515264 a552037515392 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037515392 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r117)))
  · exact Or.inl (branch_weaken a552037515264 a552037515776 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037515776 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r117)))
  · exact Or.inl (branch_weaken a552037515264 a552037517312 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037517312 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r117)))
  · exact Or.inl (branch_weaken a552037515264 a552037523456 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037523456 a552045931136 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a552045936746 a552045931136 (by decide +kernel) (by decide +kernel) r117)))
  · exact Or.inl (branch_weaken a552037515264 a552037548032 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037548032 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a552037515264 a552037646336 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037646336 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a552037515264 a552038039552 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a552038039552 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a552037515264 a552039612416 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a552039612416 a552044494976 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a552044494976) (by decide +kernel) (transport p5_23014 p4_1023 a551911719530 a552044494976 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a552037515264 a552045903872 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552045903872 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a552037515264 a689780564000 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34012 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a552037515264 a552037515264 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552037515264 a561181229570 ((3,2),false) (by decide +kernel) (by decide +kernel) r81)
  · exact Or.inl (branch_weaken a552037515264 a552037515264 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a552037515264 a560627449856 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a560627449856 a561181229570 (by decide +kernel) r81))
  · exact Or.inl (branch_weaken a552037515264 a586397253632 ((4,1),false) (by decide +kernel) (by decide +kernel) r1)
  · exact Or.inl (branch_weaken a552037515264 a689476468736 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a689476468736 a689780564000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34012 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a552037515264 a552037515264 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a551936851968 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,3),false)}

def a551936851970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,3),false),((4,3),false)}

def a551936851976 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,3),false),((4,3),false)}

def a551936852000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,3),false),((4,3),false)}

def a551936852096 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551936852480 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((3,3),false),((4,3),false)}

def a551936854016 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((3,3),false),((4,3),false)}

def a551936860160 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((3,3),false),((4,3),false)}

def a551936884736 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551936983040 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,3),false),((4,3),false)}

def a551937376256 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,3),false),((4,3),false)}

def a551938949120 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,3),false),((4,3),false)}

def a551943831680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,0),false),((3,3),false),((4,3),false)}

def a551945240576 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

def a551945267840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((1,1),false),((1,2),false),((1,3),true),((2,3),false),((3,0),false),((3,3),false),((4,3),false)}

theorem r212 : RobS (insert first (PHP 5 4)) 2 (↑a551936851968 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a551936851968 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a551936851968 a551936851970 (by decide +kernel) (cube_mono a551936851970 a551945273450 (by decide +kernel) r118))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a551936851968 a551936851970 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936851970 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a551936851968 a551936851976 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936851976 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a551936851968 a551936852000 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936852000 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a551936851968 a551936852096 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936852096 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a551936851968 a551936852480 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936852480 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a551936851968 a551936854016 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936854016 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a551936851968 a551936860160 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936860160 a551945267840 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a551945273450 a551945267840 (by decide +kernel) (by decide +kernel) r118)))
  · exact Or.inl (branch_weaken a551936851968 a551936884736 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936884736 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a551936851968 a551936983040 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a551936983040 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a551936851968 a551937376256 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a551937376256 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a551936851968 a551938949120 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a551938949120 a551943831680 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((2,3),true)) (by decide +kernel) 1 (↑a551943831680) (by decide +kernel) (transport p5_23014 p4_0123 a551911719530 a551943831680 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a551936851968 a551945240576 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a551945240576 a551945273450 (by decide +kernel) r118))
  · exact Or.inl (branch_weaken a551936851968 a551936851968 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551936851968 a689780564000 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34012 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a551936851968 a586901096456 ((3,2),false) (by decide +kernel) (by decide +kernel) r78)
  · exact Or.inl (branch_weaken a551936851968 a551936851968 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a551936851968 a560526786560 ((4,0),false) (by decide +kernel) (by decide +kernel) r2)
  · exact Or.inl (branch_weaken a551936851968 a586296590336 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a586296590336 a586901096456 (by decide +kernel) r78))
  · exact Or.inl (branch_weaken a551936851968 a689375805440 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a689375805440 a689780564000 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a689780564000) (by decide +kernel) (transport p5_34012 p4_3012 a551911719530 a689780564000 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a551936851968 a551936851968 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a584249769984 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,1),false),((4,3),false)}

def a584249769986 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,1),false),((4,3),false)}

def a584249769992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((4,1),false),((4,3),false)}

def a584249770016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((4,1),false),((4,3),false)}

def a584249770112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,1),false),((4,3),false)}

def a584249770496 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((4,1),false),((4,3),false)}

def a584249772032 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((4,1),false),((4,3),false)}

def a584249778176 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((4,1),false),((4,3),false)}

def a584249802752 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((4,1),false),((4,3),false)}

def a584249901056 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,1),false),((4,3),false)}

def a584250294272 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((4,1),false),((4,3),false)}

def a584250336776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false),((4,3),false)}

def a584251867136 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((4,1),false),((4,3),false)}

def a584258158592 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((4,1),false),((4,3),false)}

def a584283324416 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,1),false),((4,3),false)}

def a584786640896 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,2),false),((4,1),false),((4,3),false)}

def a585902358656 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,1),false),((4,3),false)}

def a662098157600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r213 : RobS (insert first (PHP 5 4)) 2 (↑a584249769984 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a584249769984 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a584249769984 a584249769986 (by decide +kernel) (cube_mono a584249769986 a584250296486 (by decide +kernel) r136))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a584249769984 a584249769986 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a584249769986 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a584249769984 a584249769992 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584249769992 a584250336776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a584250296486 a584250336776 (by decide +kernel) (by decide +kernel) r136)))
  · exact Or.inl (branch_weaken a584249769984 a584249770016 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a584249770016 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a584249769984 a584249770112 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584249770112 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a584249769984 a584249770496 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a584249770496 a584250336776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a584250296486 a584250336776 (by decide +kernel) (by decide +kernel) r136)))
  · exact Or.inl (branch_weaken a584249769984 a584249772032 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584249772032 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a584249769984 a584249778176 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a584249778176 a584250336776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a584250296486 a584250336776 (by decide +kernel) (by decide +kernel) r136)))
  · exact Or.inl (branch_weaken a584249769984 a584249802752 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584249802752 a584250336776 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a584250296486 a584250336776 (by decide +kernel) (by decide +kernel) r136)))
  · exact Or.inl (branch_weaken a584249769984 a584249901056 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a584249901056 a584260651016 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a584249769984 a584250294272 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584250294272 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a584249769984 a584251867136 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a584251867136 a584260651016 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a584249769984 a584258158592 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584258158592 a584260651016 (by decide +kernel) r94))
  · exact Or.inl (branch_weaken a584249769984 a584283324416 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a584283324416 a585902358656 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a585902358656) (by decide +kernel) (transport p5_34012 p4_1023 a551911719530 a585902358656 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a584249769984 a584249769984 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584249769984 a584786640896 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a584786640896 a585902358656 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a585902358656) (by decide +kernel) (transport p5_34012 p4_1023 a551911719530 a585902358656 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a584249769984 a586397253632 ((3,3),false) (by decide +kernel) (by decide +kernel) r1)
  · exact Or.inl (branch_weaken a584249769984 a662098157600 ((4,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a662098157600) (by decide +kernel) (transport p5_43012 p4_1032 a551911719530 a662098157600 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a584249769984 a584249769984 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584249769984 a726017376770 ((4,2),false) (by decide +kernel) (by decide +kernel) r82)
  · exact Or.inl (branch_weaken a584249769984 a584249769984 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a171932909568 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,1),false),((4,2),false)}

def a171932909570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,1),false),((4,2),false)}

def a171932909576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((4,1),false),((4,2),false)}

def a171932909600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((4,1),false),((4,2),false)}

def a171932909696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,1),false),((4,2),false)}

def a171932910080 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((4,1),false),((4,2),false)}

def a171932911616 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((4,1),false),((4,2),false)}

def a171932917760 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((4,1),false),((4,2),false)}

def a171932942336 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((4,1),false),((4,2),false)}

def a171933040640 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,1),false),((4,2),false)}

def a171933433856 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((4,1),false),((4,2),false)}

def a171933476360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,1),false),((4,2),false)}

def a171935006720 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((4,1),false),((4,2),false)}

def a171941298176 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((4,1),false),((4,2),false)}

def a171966464000 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,1),false),((4,2),false)}

def a174080393216 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false),((4,1),false),((4,2),false)}

def a174384488480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,1),false),((4,2),false)}

def a457556656256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,1),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r214 : RobS (insert first (PHP 5 4)) 2 (↑a171932909568 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a171932909568 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a171932909568 a171932909570 (by decide +kernel) (cube_mono a171932909570 a171933436070 (by decide +kernel) r138))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a171932909568 a171932909570 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a171932909570 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a171932909568 a171932909576 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171932909576 a171933476360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a171933436070 a171933476360 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a171932909568 a171932909600 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171932909600 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a171932909568 a171932909696 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a171932909696 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a171932909568 a171932910080 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a171932910080 a171933476360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a171933436070 a171933476360 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a171932909568 a171932911616 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171932911616 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a171932909568 a171932917760 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171932917760 a171933476360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a171933436070 a171933476360 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a171932909568 a171932942336 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a171932942336 a171933476360 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a171933436070 a171933476360 (by decide +kernel) (by decide +kernel) r138)))
  · exact Or.inl (branch_weaken a171932909568 a171933040640 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a171933040640 a171943790600 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a171932909568 a171933433856 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171933433856 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a171932909568 a171935006720 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171935006720 a171943790600 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a171932909568 a171941298176 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a171941298176 a171943790600 (by decide +kernel) r95))
  · exact Or.inl (branch_weaken a171932909568 a171966464000 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a171966464000 a174384488480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a174384488480) (by decide +kernel) (transport p5_34012 p4_1032 a551911719530 a174384488480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a171932909568 a171932909568 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171932909568 a172469780480 ((3,2),false) (by decide +kernel) (by decide +kernel) r3)
  · exact Or.inl (branch_weaken a171932909568 a174080393216 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a174080393216 a174384488480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a174384488480) (by decide +kernel) (transport p5_34012 p4_1032 a551911719530 a174384488480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a171932909568 a457556656256 ((4,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457556656256) (by decide +kernel) (transport p5_43012 p4_1023 a551911719530 a457556656256 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a171932909568 a171932909568 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171932909568 a171932909568 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171932909568 a726017376770 ((4,3),false) (by decide +kernel) (by decide +kernel) r82)

def a558379302912 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,0),false),((4,3),false)}

def a558379302914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379302920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379302944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379303040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379303424 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379304960 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379311104 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379335680 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379433984 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379477250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false),((4,3),false)}

def a558379827200 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,0),false),((4,3),false)}

def a558381400064 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((4,0),false),((4,3),false)}

def a558387691520 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558513520640 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,0),false),((4,3),false)}

def a558916173824 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false),((4,0),false),((4,3),false)}

def a560132554880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,0),false),((4,3),false)}

def a661997494304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

def a713132869640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r215 : RobS (insert first (PHP 5 4)) 2 (↑a558379302912 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a558379302912 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558379302912 a558379302914 (by decide +kernel) (cube_mono a558379302914 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r139)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a558379302912 a558379302914 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379302914 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a558379302912 a558379302920 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379302920 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a558379302912 a558379302944 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379302944 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a558379302912 a558379303040 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379303040 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a558379302912 a558379303424 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379303424 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a558379302912 a558379304960 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379304960 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a558379302912 a558379311104 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379311104 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a558379302912 a558379335680 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379335680 a558379477250 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a558379434665 a558379477250 (by decide +kernel) (by decide +kernel) r139)))
  · exact Or.inl (branch_weaken a558379302912 a558379433984 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379433984 a558379434665 (by decide +kernel) r139))
  · exact Or.inl (branch_weaken a558379302912 a558379827200 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558379827200 a558390379010 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a558379302912 a558381400064 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558381400064 a558390379010 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a558379302912 a558387691520 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558387691520 a558390379010 (by decide +kernel) r96))
  · exact Or.inl (branch_weaken a558379302912 a558379302912 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379302912 a558513520640 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a558513520640 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558379302912 a558916173824 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a558916173824 a560132554880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a560132554880) (by decide +kernel) (transport p5_34012 p4_0123 a551911719530 a560132554880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a558379302912 a560526786560 ((3,3),false) (by decide +kernel) (by decide +kernel) r2)
  · exact Or.inl (branch_weaken a558379302912 a558379302912 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558379302912 a661997494304 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661997494304) (by decide +kernel) (transport p5_43012 p4_0132 a551911719530 a661997494304 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a558379302912 a713132869640 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713132869640) (by decide +kernel) (transport p5_43012 p4_0231 a551911719530 a713132869640 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a558379302912 a558379302912 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a146062442496 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,0),false),((4,2),false)}

def a146062442498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062442504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062442528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062442624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062443008 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062444544 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062450688 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062475264 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062573568 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062616834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false),((4,2),false)}

def a146062966784 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,0),false),((4,2),false)}

def a146064539648 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((4,0),false),((4,2),false)}

def a146070831104 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,0),false),((4,2),false)}

def a146196660224 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,1),false),((4,0),false),((4,2),false)}

def a148209926144 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,0),false),((4,2),false)}

def a148614684704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),false),((4,2),false)}

def a457455992960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r216 : RobS (insert first (PHP 5 4)) 2 (↑a146062442496 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a146062442496 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a146062442496 a146062442498 (by decide +kernel) (cube_mono a146062442498 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r140)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a146062442496 a146062442498 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062442498 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a146062442496 a146062442504 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062442504 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a146062442496 a146062442528 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062442528 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a146062442496 a146062442624 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062442624 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a146062442496 a146062443008 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062443008 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a146062442496 a146062444544 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062444544 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a146062442496 a146062450688 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062450688 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a146062442496 a146062475264 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062475264 a146062616834 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a146062574249 a146062616834 (by decide +kernel) (by decide +kernel) r140)))
  · exact Or.inl (branch_weaken a146062442496 a146062573568 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062573568 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a146062442496 a146062966784 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062966784 a146073518594 (by decide +kernel) r97))
  · exact Or.inl (branch_weaken a146062442496 a146064539648 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146064539648 a146073518594 (by decide +kernel) r97))
  · exact Or.inl (branch_weaken a146062442496 a146070831104 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a146070831104 a146073518594 (by decide +kernel) r97))
  · exact Or.inl (branch_weaken a146062442496 a146062442496 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146062442496 a146196660224 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a146196660224 a148614684704 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a146062442496 a146599313408 ((3,2),false) (by decide +kernel) (by decide +kernel) r4)
  · exact Or.inl (branch_weaken a146062442496 a148209926144 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a148209926144 a148614684704 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a146062442496 a146062442496 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146062442496 a457455992960 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457455992960) (by decide +kernel) (transport p5_43012 p4_0123 a551911719530 a457455992960 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a146062442496 a146062442496 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146062442496 a713132869640 ((4,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713132869640) (by decide +kernel) (transport p5_43012 p4_0231 a551911719530 a713132869640 (by decide +kernel) RUPResearch.KernelBase.r24)))

def a43083890688 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,0),false),((4,1),false)}

def a43083890690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43083890696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((4,0),false),((4,1),false)}

def a43083890720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((4,0),false),((4,1),false)}

def a43083890816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((4,0),false),((4,1),false)}

def a43083891200 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43083892736 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((4,0),false),((4,1),false)}

def a43083898880 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((4,0),false),((4,1),false)}

def a43083923456 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((4,0),false),((4,1),false)}

def a43084021760 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43084414976 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((4,0),false),((4,1),false)}

def a43084457480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((4,0),false),((4,1),false)}

def a43085987840 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((4,0),false),((4,1),false)}

def a43092279296 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((4,0),false),((4,1),false)}

def a43620761600 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,2),false),((4,0),false),((4,1),false)}

def a45231374336 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false),((4,0),false),((4,1),false)}

theorem r217 : RobS (insert first (PHP 5 4)) 2 (↑a43083890688 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a43083890688 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a43083890688 a43083890690 (by decide +kernel) (cube_mono a43083890690 a43084417190 (by decide +kernel) r142))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a43083890688 a43083890690 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a43083890690 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a43083890688 a43083890696 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a43083890696 a43084457480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a43084417190 a43084457480 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a43083890688 a43083890720 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a43083890720 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a43083890688 a43083890816 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a43083890816 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a43083890688 a43083891200 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a43083891200 a43084457480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a43084417190 a43084457480 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a43083890688 a43083892736 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a43083892736 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a43083890688 a43083898880 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a43083898880 a43084457480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a43084417190 a43084457480 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a43083890688 a43083923456 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a43083923456 a43084457480 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a43084417190 a43084457480 (by decide +kernel) (by decide +kernel) r142)))
  · exact Or.inl (branch_weaken a43083890688 a43084021760 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a43084021760 a43094771720 (by decide +kernel) r99))
  · exact Or.inl (branch_weaken a43083890688 a43084414976 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a43084414976 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a43083890688 a43085987840 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a43085987840 a43094771720 (by decide +kernel) r99))
  · exact Or.inl (branch_weaken a43083890688 a43092279296 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a43092279296 a43094771720 (by decide +kernel) r99))
  · exact Or.inl (branch_weaken a43083890688 a43117445120 ((3,0),false) (by decide +kernel) (by decide +kernel) r5)
  · exact Or.inl (branch_weaken a43083890688 a43083890688 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43083890688 a43620761600 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a43620761600 a45785154050 (by decide +kernel) r85))
  · exact Or.inl (branch_weaken a43083890688 a45231374336 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a45231374336 a45785154050 (by decide +kernel) r85))
  · exact Or.inl (branch_weaken a43083890688 a43083890688 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43083890688 a43083890688 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a43083890688 a457556656256 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457556656256) (by decide +kernel) (transport p5_43012 p4_1023 a551911719530 a457556656256 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a43083890688 a662098157600 ((4,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a662098157600) (by decide +kernel) (transport p5_43012 p4_1032 a551911719530 a662098157600 (by decide +kernel) RUPResearch.KernelBase.r24)))

def a42983227392 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,0),false),((4,1),false)}

def a42983227394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((4,0),false),((4,1),false)}

def a42983227400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,0),false),((4,1),false)}

def a42983227424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((4,0),false),((4,1),false)}

def a42983227520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((4,0),false),((4,1),false)}

def a42983227904 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((4,0),false),((4,1),false)}

def a42983229440 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((4,0),false),((4,1),false)}

def a42983235584 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((4,0),false),((4,1),false)}

def a42983260160 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((4,0),false),((4,1),false)}

def a42983358464 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((4,0),false),((4,1),false)}

def a42983401730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((4,0),false),((4,1),false)}

def a42983751680 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((4,0),false),((4,1),false)}

def a42985324544 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((4,0),false),((4,1),false)}

def a42991616000 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((4,0),false),((4,1),false)}

def a43520098304 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false),((4,0),false),((4,1),false)}

def a45130711040 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,0),false),((4,1),false)}

theorem r218 : RobS (insert first (PHP 5 4)) 2 (↑a42983227392 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a42983227392 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a42983227392 a42983227394 (by decide +kernel) (cube_mono a42983227394 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a42983359145 a42983401730 (by decide +kernel) (by decide +kernel) r143)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a42983227392 a42983227394 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983227394 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a42983359145 a42983401730 (by decide +kernel) (by decide +kernel) r143)))
  · exact Or.inl (branch_weaken a42983227392 a42983227400 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983227400 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a42983227392 a42983227424 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983227424 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a42983227392 a42983227520 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983227520 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a42983227392 a42983227904 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983227904 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a42983227392 a42983229440 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983229440 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a42983359145 a42983401730 (by decide +kernel) (by decide +kernel) r143)))
  · exact Or.inl (branch_weaken a42983227392 a42983235584 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983235584 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a42983359145 a42983401730 (by decide +kernel) (by decide +kernel) r143)))
  · exact Or.inl (branch_weaken a42983227392 a42983260160 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983260160 a42983401730 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a42983359145 a42983401730 (by decide +kernel) (by decide +kernel) r143)))
  · exact Or.inl (branch_weaken a42983227392 a42983358464 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983358464 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a42983227392 a42983751680 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983751680 a42994303490 (by decide +kernel) r100))
  · exact Or.inl (branch_weaken a42983227392 a42985324544 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a42985324544 a42994303490 (by decide +kernel) r100))
  · exact Or.inl (branch_weaken a42983227392 a42991616000 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a42991616000 a42994303490 (by decide +kernel) r100))
  · exact Or.inl (branch_weaken a42983227392 a42983227392 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42983227392 a43117445120 ((3,1),false) (by decide +kernel) (by decide +kernel) r5)
  · exact Or.inl (branch_weaken a42983227392 a43520098304 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a43520098304 a45735217160 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a42983227392 a45130711040 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a45130711040 a45735217160 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a42983227392 a42983227392 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42983227392 a42983227392 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42983227392 a457455992960 ((4,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,3),true)) (by decide +kernel) 1 (↑a457455992960) (by decide +kernel) (transport p5_43012 p4_0123 a551911719530 a457455992960 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a42983227392 a661997494304 ((4,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661997494304) (by decide +kernel) (transport p5_43012 p4_0132 a551911719530 a661997494304 (by decide +kernel) RUPResearch.KernelBase.r24)))

def a36641439744 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,3),false),((4,1),false)}

def a36641439746 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,3),false),((4,1),false)}

def a36641439752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,3),false),((4,1),false)}

def a36641439776 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((3,3),false),((4,1),false)}

def a36641439872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((3,3),false),((4,1),false)}

def a36641440256 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((3,3),false),((4,1),false)}

def a36641441792 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((3,3),false),((4,1),false)}

def a36641447936 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((3,3),false),((4,1),false)}

def a36641472512 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((3,3),false),((4,1),false)}

def a36641570816 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,3),false),((4,1),false)}

def a36641964032 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,3),false),((4,1),false)}

def a36642006536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((3,3),false),((4,1),false)}

def a36643536896 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((3,3),false),((4,1),false)}

def a36649828352 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((3,3),false),((4,1),false)}

theorem r219 : RobS (insert first (PHP 5 4)) 2 (↑a36641439744 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a36641439744 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a36641439744 a36641439746 (by decide +kernel) (cube_mono a36641439746 a36641966246 (by decide +kernel) r144))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a36641439744 a36641439746 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a36641439746 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a36641439744 a36641439752 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36641439752 a36642006536 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a36641966246 a36642006536 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a36641439744 a36641439776 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a36641439776 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a36641439744 a36641439872 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36641439872 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a36641439744 a36641440256 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a36641440256 a36642006536 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a36641966246 a36642006536 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a36641439744 a36641441792 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36641441792 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a36641439744 a36641447936 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a36641447936 a36642006536 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a36641966246 a36642006536 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a36641439744 a36641472512 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36641472512 a36642006536 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a36641966246 a36642006536 (by decide +kernel) (by decide +kernel) r144)))
  · exact Or.inl (branch_weaken a36641439744 a36641570816 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a36641570816 a36652320776 (by decide +kernel) r103))
  · exact Or.inl (branch_weaken a36641439744 a36641964032 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a36641964032 a36641966246 (by decide +kernel) r144))
  · exact Or.inl (branch_weaken a36641439744 a36643536896 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a36643536896 a36652320776 (by decide +kernel) r103))
  · exact Or.inl (branch_weaken a36641439744 a36649828352 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36649828352 a36652320776 (by decide +kernel) r103))
  · exact Or.inl (branch_weaken a36641439744 a174384488480 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a174384488480) (by decide +kernel) (transport p5_34012 p4_1032 a551911719530 a174384488480 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a36641439744 a36641439744 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36641439744 a45785154050 ((3,2),false) (by decide +kernel) (by decide +kernel) r85)
  · exact Or.inl (branch_weaken a36641439744 a36641439744 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36641439744 a45231374336 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a45231374336 a45785154050 (by decide +kernel) r85))
  · exact Or.inl (branch_weaken a36641439744 a36641439744 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a36641439744 a174080393216 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a174080393216 a174384488480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a174384488480) (by decide +kernel) (transport p5_34012 p4_1032 a551911719530 a174384488480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a36641439744 a586397253632 ((4,3),false) (by decide +kernel) (by decide +kernel) r1)

def a10770972672 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,3),false),((4,0),false)}

def a10770972674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a10770972680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,3),false),((4,0),false)}

def a10770972704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,3),false),((4,0),false)}

def a10770972800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a10770973184 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a10770974720 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((3,3),false),((4,0),false)}

def a10770980864 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((3,3),false),((4,0),false)}

def a10771005440 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a10771103744 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a10771147010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((3,0),false),((3,3),false),((4,0),false)}

def a10771496960 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,3),false),((4,0),false)}

def a10773069824 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,3),false),((4,0),false)}

def a10779361280 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,3),false),((4,0),false)}

theorem r220 : RobS (insert first (PHP 5 4)) 2 (↑a10770972672 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a10770972672 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10770972672 a10770972674 (by decide +kernel) (cube_mono a10770972674 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r151)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10770972672 a10770972674 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770972674 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r151)))
  · exact Or.inl (branch_weaken a10770972672 a10770972680 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770972680 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a10770972672 a10770972704 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770972704 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a10770972672 a10770972800 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770972800 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a10770972672 a10770973184 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770973184 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a10770972672 a10770974720 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770974720 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r151)))
  · exact Or.inl (branch_weaken a10770972672 a10770980864 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10770980864 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r151)))
  · exact Or.inl (branch_weaken a10770972672 a10771005440 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10771005440 a10771147010 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a10771104425 a10771147010 (by decide +kernel) (by decide +kernel) r151)))
  · exact Or.inl (branch_weaken a10770972672 a10771103744 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a10771103744 a10771104425 (by decide +kernel) r151))
  · exact Or.inl (branch_weaken a10770972672 a10771496960 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a10771496960 a10782048770 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a10770972672 a10773069824 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a10773069824 a10782048770 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a10770972672 a10779361280 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10779361280 a10782048770 (by decide +kernel) r110))
  · exact Or.inl (branch_weaken a10770972672 a10770972672 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10770972672 a148614684704 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a10770972672 a45735217160 ((3,2),false) (by decide +kernel) (by decide +kernel) r83)
  · exact Or.inl (branch_weaken a10770972672 a10770972672 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10770972672 a10770972672 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10770972672 a45130711040 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a45130711040 a45735217160 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a10770972672 a148209926144 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a148209926144 a148614684704 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a10770972672 a560526786560 ((4,3),false) (by decide +kernel) (by decide +kernel) r2)

def a138110042112 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,2),false),((4,2),false)}

def a138110042114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,2),false),((4,2),false)}

def a138110042120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,2),false),((4,2),false)}

def a138110042144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((3,2),false),((4,2),false)}

def a138110042240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((3,2),false),((4,2),false)}

def a138110042624 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((3,2),false),((4,2),false)}

def a138110044160 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((3,2),false),((4,2),false)}

def a138110050304 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((3,2),false),((4,2),false)}

def a138110074880 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((3,2),false),((4,2),false)}

def a138110173184 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,2),false),((4,2),false)}

def a138110566400 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,2),false),((4,2),false)}

def a138112139264 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((3,2),false),((4,2),false)}

def a138112178720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,2),false),((3,1),false),((3,2),false),((4,2),false)}

def a138118430720 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((3,2),false),((4,2),false)}

theorem r221 : RobS (insert first (PHP 5 4)) 2 (↑a138110042112 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a138110042112 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a138110042112 a138110042114 (by decide +kernel) (cube_mono a138110042114 a138112147610 (by decide +kernel) r146))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a138110042112 a138110042114 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110042114 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a138110042112 a138110042120 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110042120 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a138110042112 a138110042144 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110042144 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r146)))
  · exact Or.inl (branch_weaken a138110042112 a138110042240 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110042240 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a138110042112 a138110042624 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110042624 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r146)))
  · exact Or.inl (branch_weaken a138110042112 a138110044160 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110044160 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r146)))
  · exact Or.inl (branch_weaken a138110042112 a138110050304 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110050304 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a138110042112 a138110074880 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110074880 a138112178720 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138112147610 a138112178720 (by decide +kernel) (by decide +kernel) r146)))
  · exact Or.inl (branch_weaken a138110042112 a138110173184 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110173184 a138120142880 (by decide +kernel) r102))
  · exact Or.inl (branch_weaken a138110042112 a138110566400 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110566400 a138120142880 (by decide +kernel) r102))
  · exact Or.inl (branch_weaken a138110042112 a138112139264 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138112139264 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a138110042112 a138118430720 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a138118430720 a138120142880 (by decide +kernel) r102))
  · exact Or.inl (branch_weaken a138110042112 a688981573760 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a138110042112 a138110042112 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138110042112 a138110042112 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138110042112 a148864369154 ((3,3),false) (by decide +kernel) (by decide +kernel) r84)
  · exact Or.inl (branch_weaken a138110042112 a146699976704 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146699976704 a148864369154 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a138110042112 a172469780480 ((4,1),false) (by decide +kernel) (by decide +kernel) r3)
  · exact Or.inl (branch_weaken a138110042112 a138110042112 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138110042112 a687865856000 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687865856000 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a35030827008 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((3,2),false),((4,1),false)}

def a35030827010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,2),false),((4,1),false)}

def a35030827016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,1),false),((3,2),false),((4,1),false)}

def a35030827040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((3,2),false),((4,1),false)}

def a35030827136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,1),false),((3,2),false),((4,1),false)}

def a35030827520 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false),((3,2),false),((4,1),false)}

def a35030829056 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false),((3,2),false),((4,1),false)}

def a35030835200 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false),((3,2),false),((4,1),false)}

def a35030859776 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false),((3,2),false),((4,1),false)}

def a35030958080 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,1),false),((3,2),false),((4,1),false)}

def a35031351296 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,1),false),((3,2),false),((4,1),false)}

def a35031393800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),true),((1,2),false),((1,3),false),((2,1),false),((3,1),false),((3,2),false),((4,1),false)}

def a35032924160 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,1),false),((3,2),false),((4,1),false)}

def a35039215616 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,1),false),((3,2),false),((4,1),false)}

theorem r222 : RobS (insert first (PHP 5 4)) 2 (↑a35030827008 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a35030827008 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a35030827008 a35030827010 (by decide +kernel) (cube_mono a35030827010 a35031353510 (by decide +kernel) r147))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a35030827008 a35030827010 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35030827010 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a35030827008 a35030827016 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a35030827016 a35031393800 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a35031353510 a35031393800 (by decide +kernel) (by decide +kernel) r147)))
  · exact Or.inl (branch_weaken a35030827008 a35030827040 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35030827040 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a35030827008 a35030827136 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a35030827136 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a35030827008 a35030827520 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35030827520 a35031393800 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a35031353510 a35031393800 (by decide +kernel) (by decide +kernel) r147)))
  · exact Or.inl (branch_weaken a35030827008 a35030829056 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a35030829056 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a35030827008 a35030835200 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35030835200 a35031393800 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a35031353510 a35031393800 (by decide +kernel) (by decide +kernel) r147)))
  · exact Or.inl (branch_weaken a35030827008 a35030859776 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a35030859776 a35031393800 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a35031353510 a35031393800 (by decide +kernel) (by decide +kernel) r147)))
  · exact Or.inl (branch_weaken a35030827008 a35030958080 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a35030958080 a35041708040 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a35030827008 a35031351296 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a35031351296 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a35030827008 a35032924160 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35032924160 a35041708040 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a35030827008 a35039215616 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a35039215616 a35041708040 (by decide +kernel) r104))
  · exact Or.inl (branch_weaken a35030827008 a585902358656 ((3,0),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a585902358656) (by decide +kernel) (transport p5_34012 p4_1023 a551911719530 a585902358656 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a35030827008 a35030827008 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35030827008 a35030827008 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35030827008 a45785154050 ((3,3),false) (by decide +kernel) (by decide +kernel) r85)
  · exact Or.inl (branch_weaken a35030827008 a43620761600 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a43620761600 a45785154050 (by decide +kernel) r85))
  · exact Or.inl (branch_weaken a35030827008 a35030827008 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a35030827008 a172469780480 ((4,2),false) (by decide +kernel) (by decide +kernel) r3)
  · exact Or.inl (branch_weaken a35030827008 a584786640896 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584786640896 a585902358656 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a585902358656) (by decide +kernel) (transport p5_34012 p4_1023 a551911719530 a585902358656 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a138009378816 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((3,2),false),((4,2),false)}

def a138009378818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,2),false),((4,2),false)}

def a138009378824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((3,2),false),((4,2),false)}

def a138009378848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((3,2),false),((4,2),false)}

def a138009378944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a138009379328 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false),((3,2),false),((4,2),false)}

def a138009380864 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false),((3,2),false),((4,2),false)}

def a138009387008 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false),((3,2),false),((4,2),false)}

def a138009411584 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false),((3,2),false),((4,2),false)}

def a138009509888 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((3,0),false),((3,2),false),((4,2),false)}

def a138009903104 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((3,0),false),((3,2),false),((4,2),false)}

def a138011475968 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((3,0),false),((3,2),false),((4,2),false)}

def a138011515424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),false),((2,2),false),((3,0),false),((3,2),false),((4,2),false)}

def a138017767424 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((3,0),false),((3,2),false),((4,2),false)}

theorem r223 : RobS (insert first (PHP 5 4)) 2 (↑a138009378816 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a138009378816 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a138009378816 a138009378818 (by decide +kernel) (cube_mono a138009378818 a138011484314 (by decide +kernel) r149))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a138009378816 a138009378818 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009378818 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a138009378816 a138009378824 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009378824 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a138009378816 a138009378848 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009378848 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r149)))
  · exact Or.inl (branch_weaken a138009378816 a138009378944 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009378944 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a138009378816 a138009379328 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009379328 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r149)))
  · exact Or.inl (branch_weaken a138009378816 a138009380864 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009380864 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r149)))
  · exact Or.inl (branch_weaken a138009378816 a138009387008 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009387008 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a138009378816 a138009411584 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009411584 a138011515424 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a138011484314 a138011515424 (by decide +kernel) (by decide +kernel) r149)))
  · exact Or.inl (branch_weaken a138009378816 a138009509888 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009509888 a138019479584 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a138009378816 a138009903104 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009903104 a138019479584 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a138009378816 a138011475968 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138011475968 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a138009378816 a138017767424 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a138017767424 a138019479584 (by decide +kernel) r106))
  · exact Or.inl (branch_weaken a138009378816 a138009378816 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138009378816 a688981573760 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a138009378816 a138009378816 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138009378816 a174584236040 ((3,3),false) (by decide +kernel) (by decide +kernel) r80)
  · exact Or.inl (branch_weaken a138009378816 a146599313408 ((4,0),false) (by decide +kernel) (by decide +kernel) r4)
  · exact Or.inl (branch_weaken a138009378816 a172369117184 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a172369117184 a174584236040 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a138009378816 a138009378816 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a138009378816 a687765192704 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687765192704 a688981573760 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a688981573760) (by decide +kernel) (transport p5_34012 p4_2013 a551911719530 a688981573760 (by decide +kernel) RUPResearch.KernelBase.r24))))

#print axioms r223

end RUPResearch.KernelDominance6
