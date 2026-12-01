import KernelDominance6Node0

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a572653568 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,0),false),((3,2),false)}

def a572653570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false)}

def a572653576 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false)}

def a572653600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false)}

def a572653696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false)}

def a572654080 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false)}

def a572655616 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false)}

def a572661760 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false)}

def a572686336 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false)}

def a9162588160 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false)}

def a34932391936 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,1),false)}

def a138011607040 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,2),false)}

def a550328467456 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,3),false)}

def a585904851080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,1),false),((4,3),false)}

def a586907551880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r16 : RobS (insert first (PHP 5 4)) 1 (↑a572653568 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a572653568 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a572653568 a572653570 (by decide +kernel) (good_php_insert_witness (C := first) (U := a572653570) ((2,3),true) ((3,3),true) (good_php_transport p5_23014 p4_0213 RUPResearch.KernelBase.u133642 a572653570 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a572653568 a572653570 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a572653570) ((2,3),true) ((3,3),true) (good_php_transport p5_23014 p4_0213 RUPResearch.KernelBase.u133642 a572653570 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a572653576 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a572653576) ((2,3),true) ((3,3),true) (good_php_transport p5_23014 p4_0213 RUPResearch.KernelBase.u2099722 a572653576 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a572653600 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a572653600) ((2,3),true) ((3,3),true) (good_php_transport p5_23014 p4_2013 RUPResearch.KernelBase.u133642 a572653600 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a572653696 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a572653696) ((2,3),true) ((3,3),true) (good_php_transport p5_23014 p4_0231 RUPResearch.KernelBase.u2099722 a572653696 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a572654080 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a572654080) ((2,3),true) ((3,3),true) (good_php_transport p5_23104 p4_0213 RUPResearch.KernelBase.u133642 a572654080 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a572655616 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a572655616) ((2,3),true) ((3,3),true) (good_php_transport p5_23104 p4_0213 RUPResearch.KernelBase.u2099722 a572655616 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a572661760 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a572661760) ((2,3),true) ((3,3),true) (good_php_transport p5_23104 p4_2013 RUPResearch.KernelBase.u133642 a572661760 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a572686336 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a572686336) ((2,3),true) ((3,3),true) (good_php_transport p5_23104 p4_0231 RUPResearch.KernelBase.u2099722 a572686336 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a572653568 ((2,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a572653568 a586907551880 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586907551880) ((2,3),true) ((2,3),true) (good_php_transport p5_23014 p4_0213 RUPResearch.KernelBase.u689889647210 a586907551880 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a572653568 ((2,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a572653568 a585904851080 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a585904851080) ((3,3),true) ((3,3),true) (good_php_transport p5_32014 p4_0213 RUPResearch.KernelBase.u689889647210 a585904851080 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a572653568 ((3,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a572653568 a585904851080 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a585904851080) ((3,3),true) ((3,3),true) (good_php_transport p5_32014 p4_0213 RUPResearch.KernelBase.u689889647210 a585904851080 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a572653568 ((3,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a572653568 a586907551880 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586907551880) ((2,3),true) ((2,3),true) (good_php_transport p5_23014 p4_0213 RUPResearch.KernelBase.u689889647210 a586907551880 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a9162588160 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9162588160) ((2,3),true) ((3,3),true) (good_php_transport p5_23401 p4_0213 RUPResearch.KernelBase.u133642 a9162588160 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a34932391936 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34932391936) ((2,3),true) ((3,3),true) (good_php_transport p5_23401 p4_0213 RUPResearch.KernelBase.u2099722 a34932391936 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a138011607040 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138011607040) ((2,3),true) ((3,3),true) (good_php_transport p5_23401 p4_2013 RUPResearch.KernelBase.u133642 a138011607040 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a572653568 a550328467456 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550328467456) ((2,3),true) ((3,3),true) (good_php_transport p5_23401 p4_0231 RUPResearch.KernelBase.u2099722 a550328467456 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

def a168427520 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((3,1),false)}

def a168427522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false)}

def a168427528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false)}

def a168427552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false)}

def a168427648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false)}

def a168428032 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false)}

def a168429568 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false)}

def a168435712 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false)}

def a168460288 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false)}

def a8758362112 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false)}

def a34528165888 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,1),false)}

def a137607380992 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,2),false)}

def a549924241408 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,3),false)}

def a688983285920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,2),false),((4,3),false)}

def a689785446560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false),((4,3),false)}

theorem r17 : RobS (insert first (PHP 5 4)) 1 (↑a168427520 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a168427520 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a168427520 a168427522 (by decide +kernel) (good_php_insert_witness (C := first) (U := a168427522) ((2,3),true) ((3,2),true) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u133642 a168427522 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a168427520 a168427522 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168427522) ((2,3),true) ((3,2),true) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u133642 a168427522 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168427528 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168427528) ((2,3),true) ((3,2),true) (good_php_transport p5_23014 p4_1023 RUPResearch.KernelBase.u133642 a168427528 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168427552 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168427552) ((2,3),true) ((3,2),true) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u2099722 a168427552 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168427648 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168427648) ((2,3),true) ((3,2),true) (good_php_transport p5_23014 p4_0132 RUPResearch.KernelBase.u2099722 a168427648 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168428032 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168428032) ((2,3),true) ((3,2),true) (good_php_transport p5_23104 p4_0123 RUPResearch.KernelBase.u133642 a168428032 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168429568 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168429568) ((2,3),true) ((3,2),true) (good_php_transport p5_23104 p4_1023 RUPResearch.KernelBase.u133642 a168429568 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168435712 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168435712) ((2,3),true) ((3,2),true) (good_php_transport p5_23104 p4_0123 RUPResearch.KernelBase.u2099722 a168435712 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168460288 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168460288) ((2,3),true) ((3,2),true) (good_php_transport p5_23104 p4_0132 RUPResearch.KernelBase.u2099722 a168460288 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168427520 ((2,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a168427520 a168427520 ((2,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a168427520 a689785446560 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689785446560) ((2,3),true) ((2,3),true) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u689889647210 a689785446560 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a688983285920 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983285920) ((3,3),true) ((3,3),true) (good_php_transport p5_32014 p4_0123 RUPResearch.KernelBase.u689889647210 a688983285920 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a168427520 ((3,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a168427520 a168427520 ((3,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a168427520 a688983285920 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983285920) ((3,3),true) ((3,3),true) (good_php_transport p5_32014 p4_0123 RUPResearch.KernelBase.u689889647210 a688983285920 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a689785446560 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689785446560) ((2,3),true) ((2,3),true) (good_php_transport p5_23014 p4_0123 RUPResearch.KernelBase.u689889647210 a689785446560 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a8758362112 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8758362112) ((2,3),true) ((3,2),true) (good_php_transport p5_23401 p4_0123 RUPResearch.KernelBase.u133642 a8758362112 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a34528165888 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34528165888) ((2,3),true) ((3,2),true) (good_php_transport p5_23401 p4_1023 RUPResearch.KernelBase.u133642 a34528165888 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a137607380992 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137607380992) ((2,3),true) ((3,2),true) (good_php_transport p5_23401 p4_0123 RUPResearch.KernelBase.u2099722 a137607380992 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a168427520 a549924241408 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549924241408) ((2,3),true) ((3,2),true) (good_php_transport p5_23401 p4_0132 RUPResearch.KernelBase.u2099722 a549924241408 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

def a687194767520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((4,2),false),((4,3),false)}

def a687194768032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,0),false),((4,2),false),((4,3),false)}

def a687194769568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,1),false),((4,2),false),((4,3),false)}

def a687194775712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((4,2),false),((4,3),false)}

def a687194800288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((4,2),false),((4,3),false)}

def a687194898592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false),((4,2),false),((4,3),false)}

def a687195291808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((4,2),false),((4,3),false)}

def a687196864672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((4,2),false),((4,3),false)}

def a687203156128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,3),false),((4,2),false),((4,3),false)}

def a687228321952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,0),false),((4,2),false),((4,3),false)}

def a687328985248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,1),false),((4,2),false),((4,3),false)}

def a687731638432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,2),false),((4,2),false),((4,3),false)}

def a689342251168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,3),false),((4,2),false),((4,3),false)}

def a713133001385 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

def a726017903270 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r18 : RobS (insert first (PHP 5 4)) 1 (↑a687194767520 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a687194767520 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a687194767520 a726017903270 (by decide +kernel) (good_php_insert_witness (C := first) (U := a726017903270) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_2301 RUPResearch.KernelBase.u689889647210 a726017903270 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a687194767520 a726017903270 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726017903270) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_2301 RUPResearch.KernelBase.u689889647210 a726017903270 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a713133001385 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713133001385) ((4,1),true) ((4,1),true) (good_php_transport p5_40123 p4_2301 RUPResearch.KernelBase.u689889647210 a713133001385 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a687194767520 ((0,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687194767520 a687194767520 ((0,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687194767520 a687194768032 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687194768032) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_2301 RUPResearch.KernelBase.u2099722 a687194768032 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a687194769568 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687194769568) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_2310 RUPResearch.KernelBase.u2099722 a687194769568 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a687194775712 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687194775712) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_2301 RUPResearch.KernelBase.u133642 a687194775712 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a687194800288 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687194800288) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_3201 RUPResearch.KernelBase.u133642 a687194800288 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a687194898592 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687194898592) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_2301 RUPResearch.KernelBase.u2099722 a687194898592 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a687195291808 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687195291808) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_2310 RUPResearch.KernelBase.u2099722 a687195291808 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a687196864672 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687196864672) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_2301 RUPResearch.KernelBase.u133642 a687196864672 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a687203156128 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687203156128) ((3,2),true) ((3,3),true) (good_php_transport p5_04213 p4_3201 RUPResearch.KernelBase.u133642 a687203156128 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a687228321952 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687228321952) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_2301 RUPResearch.KernelBase.u2099722 a687228321952 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a687328985248 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687328985248) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_2310 RUPResearch.KernelBase.u2099722 a687328985248 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a687731638432 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687731638432) ((2,3),true) ((3,3),true) (good_php_transport p5_04312 p4_2301 RUPResearch.KernelBase.u133642 a687731638432 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a689342251168 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689342251168) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_3201 RUPResearch.KernelBase.u133642 a689342251168 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a713133001385 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713133001385) ((4,1),true) ((4,1),true) (good_php_transport p5_40123 p4_2301 RUPResearch.KernelBase.u689889647210 a713133001385 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a726017903270 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726017903270) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_2301 RUPResearch.KernelBase.u689889647210 a726017903270 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687194767520 a687194767520 ((4,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687194767520 a687194767520 ((4,3),false) (by decide +kernel) (by decide +kernel) previous)

def a584115552392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((4,1),false),((4,3),false)}

def a584115552904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((4,1),false),((4,3),false)}

def a584115554440 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((4,1),false),((4,3),false)}

def a584115560584 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((4,1),false),((4,3),false)}

def a584115585160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((4,1),false),((4,3),false)}

def a584115683464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((4,1),false),((4,3),false)}

def a584116076680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((4,1),false),((4,3),false)}

def a584117649544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((4,1),false),((4,3),false)}

def a584123941000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((4,1),false),((4,3),false)}

def a584149106824 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,0),false),((4,1),false),((4,3),false)}

def a584249770120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((4,1),false),((4,3),false)}

def a584652423304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,2),false),((4,1),false),((4,3),false)}

def a586263036040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,3),false),((4,1),false),((4,3),false)}

def a661997626025 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

def a726422135450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r19 : RobS (insert first (PHP 5 4)) 1 (↑a584115552392 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a584115552392 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a584115552392 a726422135450 (by decide +kernel) (good_php_insert_witness (C := first) (U := a726422135450) ((2,3),true) ((3,3),true) (good_php_transport p5_04123 p4_1302 RUPResearch.KernelBase.u689889647210 a726422135450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a584115552392 a726422135450 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726422135450) ((2,3),true) ((3,3),true) (good_php_transport p5_04123 p4_1302 RUPResearch.KernelBase.u689889647210 a726422135450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584115552392 a584115552392 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584115552392 a661997626025 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a661997626025) ((4,2),true) ((4,2),true) (good_php_transport p5_40123 p4_1302 RUPResearch.KernelBase.u689889647210 a661997626025 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584115552392 a584115552392 ((0,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584115552392 a584115552904 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584115552904) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_1302 RUPResearch.KernelBase.u2099722 a584115552904 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584115552392 a584115554440 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584115554440) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_1302 RUPResearch.KernelBase.u133642 a584115554440 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584115552392 a584115560584 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584115560584) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_1320 RUPResearch.KernelBase.u2099722 a584115560584 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584115552392 a584115585160 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584115585160) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_3102 RUPResearch.KernelBase.u133642 a584115585160 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584115552392 a584115683464 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584115683464) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_1302 RUPResearch.KernelBase.u2099722 a584115683464 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584115552392 a584116076680 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584116076680) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_1302 RUPResearch.KernelBase.u133642 a584116076680 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584115552392 a584117649544 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584117649544) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_1320 RUPResearch.KernelBase.u2099722 a584117649544 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584115552392 a584123941000 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584123941000) ((3,2),true) ((3,3),true) (good_php_transport p5_04213 p4_3102 RUPResearch.KernelBase.u133642 a584123941000 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584115552392 a584149106824 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584149106824) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_1302 RUPResearch.KernelBase.u2099722 a584149106824 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584115552392 a584249770120 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584249770120) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_1302 RUPResearch.KernelBase.u133642 a584249770120 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584115552392 a584652423304 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584652423304) ((2,3),true) ((3,3),true) (good_php_transport p5_04312 p4_1320 RUPResearch.KernelBase.u2099722 a584652423304 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584115552392 a586263036040 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586263036040) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_3102 RUPResearch.KernelBase.u133642 a586263036040 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584115552392 a661997626025 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a661997626025) ((4,2),true) ((4,2),true) (good_php_transport p5_40123 p4_1302 RUPResearch.KernelBase.u689889647210 a661997626025 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584115552392 a584115552392 ((4,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584115552392 a726422135450 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726422135450) ((2,3),true) ((3,3),true) (good_php_transport p5_04123 p4_1302 RUPResearch.KernelBase.u689889647210 a726422135450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584115552392 a584115552392 ((4,3),false) (by decide +kernel) (by decide +kernel) previous)

def a558345748610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((4,0),false),((4,3),false)}

def a558345749122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((4,0),false),((4,3),false)}

def a558345750658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((4,0),false),((4,3),false)}

def a558345756802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((4,0),false),((4,3),false)}

def a558345781378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((4,0),false),((4,3),false)}

def a558345879682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((4,0),false),((4,3),false)}

def a558346272898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((4,0),false),((4,3),false)}

def a558347845762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((4,0),false),((4,3),false)}

def a558354137218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((4,0),false),((4,3),false)}

def a558379303042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((4,0),false),((4,3),false)}

def a558479966338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,1),false),((4,0),false),((4,3),false)}

def a558882619522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,2),false),((4,0),false),((4,3),false)}

def a560493232258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,3),false),((4,0),false),((4,3),false)}

def a662098684070 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

def a713638291610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r20 : RobS (insert first (PHP 5 4)) 1 (↑a558345748610 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a558345748610 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a558345748610 a713638291610 (by decide +kernel) (good_php_insert_witness (C := first) (U := a713638291610) ((4,1),true) ((4,1),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u689889647210 a713638291610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a558345748610 a558345748610 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748610 a713638291610 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713638291610) ((4,1),true) ((4,1),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u689889647210 a713638291610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a662098684070 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a662098684070) ((4,2),true) ((4,2),true) (good_php_transport p5_40123 p4_0312 RUPResearch.KernelBase.u689889647210 a662098684070 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558345748610 ((0,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748610 a558345749122 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558345749122) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u133642 a558345749122 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558345750658 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558345750658) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u2099722 a558345750658 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558345756802 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558345756802) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_0321 RUPResearch.KernelBase.u2099722 a558345756802 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558345781378 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558345781378) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_3012 RUPResearch.KernelBase.u133642 a558345781378 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558345879682 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558345879682) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_0312 RUPResearch.KernelBase.u133642 a558345879682 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558346272898 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558346272898) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_0312 RUPResearch.KernelBase.u2099722 a558346272898 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558347845762 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558347845762) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_0321 RUPResearch.KernelBase.u2099722 a558347845762 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558354137218 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558354137218) ((3,2),true) ((3,3),true) (good_php_transport p5_04213 p4_3012 RUPResearch.KernelBase.u133642 a558354137218 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558379303042 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558379303042) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_0312 RUPResearch.KernelBase.u133642 a558379303042 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558479966338 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558479966338) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_0312 RUPResearch.KernelBase.u2099722 a558479966338 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558882619522 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558882619522) ((2,3),true) ((3,3),true) (good_php_transport p5_04312 p4_0321 RUPResearch.KernelBase.u2099722 a558882619522 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a560493232258 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560493232258) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_3012 RUPResearch.KernelBase.u133642 a560493232258 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558345748610 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a558345748610 a662098684070 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a662098684070) ((4,2),true) ((4,2),true) (good_php_transport p5_40123 p4_0312 RUPResearch.KernelBase.u689889647210 a662098684070 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a713638291610 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713638291610) ((4,1),true) ((4,1),true) (good_php_transport p5_04123 p4_0312 RUPResearch.KernelBase.u689889647210 a713638291610 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a558345748610 a558345748610 ((4,3),false) (by decide +kernel) (by decide +kernel) previous)

def a171798691880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((4,1),false),((4,2),false)}

def a171798692392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((4,1),false),((4,2),false)}

def a171798693928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((4,1),false),((4,2),false)}

def a171798700072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((4,1),false),((4,2),false)}

def a171798724648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((4,1),false),((4,2),false)}

def a171798822952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((4,1),false),((4,2),false)}

def a171799216168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((4,1),false),((4,2),false)}

def a171800789032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((4,1),false),((4,2),false)}

def a171807080488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false),((4,1),false),((4,2),false)}

def a171832246312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,0),false),((4,1),false),((4,2),false)}

def a171932909608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((4,1),false),((4,2),false)}

def a172335562792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,2),false),((4,1),false),((4,2),false)}

def a173946175528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a457456124585 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r21 : RobS (insert first (PHP 5 4)) 1 (↑a171798691880 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a171798691880 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a171798691880 a457456124585 (by decide +kernel) (good_php_insert_witness (C := first) (U := a457456124585) ((4,3),true) ((4,3),true) (good_php_transport p5_40123 p4_1203 RUPResearch.KernelBase.u689889647210 a457456124585 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a171798691880 a457456124585 ((0,0),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457456124585) ((4,3),true) ((4,3),true) (good_php_transport p5_40123 p4_1203 RUPResearch.KernelBase.u689889647210 a457456124585 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171798691880 a171798691880 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171798691880 a171798691880 ((0,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171798691880 a457456124585 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457456124585) ((4,3),true) ((4,3),true) (good_php_transport p5_40123 p4_1203 RUPResearch.KernelBase.u689889647210 a457456124585 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171798691880 a171798692392 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171798692392) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_1203 RUPResearch.KernelBase.u2099722 a171798692392 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171798691880 a171798693928 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171798693928) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_1203 RUPResearch.KernelBase.u133642 a171798693928 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171798691880 a171798700072 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171798700072) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_2103 RUPResearch.KernelBase.u133642 a171798700072 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171798691880 a171798724648 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171798724648) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_1230 RUPResearch.KernelBase.u2099722 a171798724648 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171798691880 a171798822952 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171798822952) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_1203 RUPResearch.KernelBase.u2099722 a171798822952 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171798691880 a171799216168 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171799216168) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_1203 RUPResearch.KernelBase.u133642 a171799216168 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171798691880 a171800789032 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171800789032) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_2103 RUPResearch.KernelBase.u133642 a171800789032 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171798691880 a171807080488 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171807080488) ((3,2),true) ((3,3),true) (good_php_transport p5_04213 p4_1230 RUPResearch.KernelBase.u2099722 a171807080488 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171798691880 a171832246312 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171832246312) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_1203 RUPResearch.KernelBase.u2099722 a171832246312 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171798691880 a171932909608 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171932909608) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_1203 RUPResearch.KernelBase.u133642 a171932909608 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171798691880 a172335562792 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172335562792) ((2,3),true) ((3,3),true) (good_php_transport p5_04312 p4_2103 RUPResearch.KernelBase.u133642 a172335562792 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171798691880 a173946175528 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a173946175528) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_1230 RUPResearch.KernelBase.u2099722 a173946175528 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171798691880 a457456124585 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457456124585) ((4,3),true) ((4,3),true) (good_php_transport p5_40123 p4_1203 RUPResearch.KernelBase.u689889647210 a457456124585 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171798691880 a171798691880 ((4,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171798691880 a171798691880 ((4,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a171798691880 a457456124585 ((4,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457456124585) ((4,3),true) ((4,3),true) (good_php_transport p5_40123 p4_1203 RUPResearch.KernelBase.u689889647210 a457456124585 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a146028888098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((4,0),false),((4,2),false)}

def a146028888610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((4,0),false),((4,2),false)}

def a146028890146 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((4,0),false),((4,2),false)}

def a146028896290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((4,0),false),((4,2),false)}

def a146028920866 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((4,0),false),((4,2),false)}

def a146029019170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((4,0),false),((4,2),false)}

def a146029412386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((4,0),false),((4,2),false)}

def a146030985250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,2),false),((4,0),false),((4,2),false)}

def a146037276706 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,3),false),((4,0),false),((4,2),false)}

def a146062442530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,0),false),((4,0),false),((4,2),false)}

def a146163105826 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,1),false),((4,0),false),((4,2),false)}

def a146565759010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,2),false),((4,0),false),((4,2),false)}

def a148176371746 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a457557182630 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,3),false),((2,1),false),((2,3),false),((3,1),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

def a715255220330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,1),false),((2,3),false),((3,1),false),((3,3),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r22 : RobS (insert first (PHP 5 4)) 1 (↑a146028888098 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a146028888098 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a146028888098 a715255220330 (by decide +kernel) (good_php_insert_witness (C := first) (U := a715255220330) ((4,1),true) ((4,1),true) (good_php_transport p5_04123 p4_0213 RUPResearch.KernelBase.u689889647210 a715255220330 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a146028888098 a146028888098 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146028888098 a715255220330 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715255220330) ((4,1),true) ((4,1),true) (good_php_transport p5_04123 p4_0213 RUPResearch.KernelBase.u689889647210 a715255220330 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146028888098 ((0,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146028888098 a457557182630 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457557182630) ((4,3),true) ((4,3),true) (good_php_transport p5_40123 p4_0213 RUPResearch.KernelBase.u689889647210 a457557182630 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146028888610 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146028888610) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_0213 RUPResearch.KernelBase.u133642 a146028888610 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146028890146 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146028890146) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_0213 RUPResearch.KernelBase.u2099722 a146028890146 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146028896290 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146028896290) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_2013 RUPResearch.KernelBase.u133642 a146028896290 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146028920866 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146028920866) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_0231 RUPResearch.KernelBase.u2099722 a146028920866 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146029019170 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146029019170) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_0213 RUPResearch.KernelBase.u133642 a146029019170 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146029412386 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146029412386) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_0213 RUPResearch.KernelBase.u2099722 a146029412386 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146030985250 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146030985250) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_2013 RUPResearch.KernelBase.u133642 a146030985250 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146037276706 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146037276706) ((3,2),true) ((3,3),true) (good_php_transport p5_04213 p4_0231 RUPResearch.KernelBase.u2099722 a146037276706 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146062442530 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146062442530) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_0213 RUPResearch.KernelBase.u133642 a146062442530 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146163105826 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146163105826) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_0213 RUPResearch.KernelBase.u2099722 a146163105826 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146565759010 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146565759010) ((2,3),true) ((3,3),true) (good_php_transport p5_04312 p4_2013 RUPResearch.KernelBase.u133642 a146565759010 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a148176371746 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148176371746) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_0231 RUPResearch.KernelBase.u2099722 a148176371746 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146028888098 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146028888098 a457557182630 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457557182630) ((4,3),true) ((4,3),true) (good_php_transport p5_40123 p4_0213 RUPResearch.KernelBase.u689889647210 a457557182630 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146028888098 a146028888098 ((4,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146028888098 a715255220330 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715255220330) ((4,1),true) ((4,1),true) (good_php_transport p5_04123 p4_0213 RUPResearch.KernelBase.u689889647210 a715255220330 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a42949672970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((4,0),false),((4,1),false)}

def a42949673482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((4,0),false),((4,1),false)}

def a42949675018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((4,0),false),((4,1),false)}

def a42949681162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((4,0),false),((4,1),false)}

def a42949705738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((4,0),false),((4,1),false)}

def a42949804042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((4,0),false),((4,1),false)}

def a42950197258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((4,0),false),((4,1),false)}

def a42951770122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((4,0),false),((4,1),false)}

def a42958061578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((4,0),false),((4,1),false)}

def a42983227402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((4,0),false),((4,1),false)}

def a43083890698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((4,0),false),((4,1),false)}

def a43486543882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,2),false),((4,0),false),((4,1),false)}

def a45097156618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,3),false),((4,0),false),((4,1),false)}

def a457961414810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

def a664119844970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false),((4,2),true),((4,3),false)}

theorem r23 : RobS (insert first (PHP 5 4)) 1 (↑a42949672970 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a42949672970 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a42949672970 a664119844970 (by decide +kernel) (good_php_insert_witness (C := first) (U := a664119844970) ((4,2),true) ((4,2),true) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u689889647210 a664119844970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a42949672970 a42949672970 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42949672970 a42949672970 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42949672970 a664119844970 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664119844970) ((4,2),true) ((4,2),true) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u689889647210 a664119844970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a457961414810 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457961414810) ((4,3),true) ((4,3),true) (good_php_transport p5_40123 p4_0123 RUPResearch.KernelBase.u689889647210 a457961414810 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a42949673482 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42949673482) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u133642 a42949673482 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a42949675018 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42949675018) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_1023 RUPResearch.KernelBase.u133642 a42949675018 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a42949681162 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42949681162) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u2099722 a42949681162 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a42949705738 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42949705738) ((2,3),true) ((3,2),true) (good_php_transport p5_04123 p4_0132 RUPResearch.KernelBase.u2099722 a42949705738 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a42949804042 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42949804042) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_0123 RUPResearch.KernelBase.u133642 a42949804042 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a42950197258 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42950197258) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_1023 RUPResearch.KernelBase.u133642 a42950197258 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a42951770122 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42951770122) ((2,3),true) ((3,2),true) (good_php_transport p5_04213 p4_0123 RUPResearch.KernelBase.u2099722 a42951770122 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a42958061578 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42958061578) ((3,2),true) ((3,3),true) (good_php_transport p5_04213 p4_0132 RUPResearch.KernelBase.u2099722 a42958061578 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a42983227402 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42983227402) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_0123 RUPResearch.KernelBase.u133642 a42983227402 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a43083890698 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43083890698) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_1023 RUPResearch.KernelBase.u133642 a43083890698 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a43486543882 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43486543882) ((2,3),true) ((3,3),true) (good_php_transport p5_04312 p4_0123 RUPResearch.KernelBase.u2099722 a43486543882 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a45097156618 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45097156618) ((2,3),true) ((3,2),true) (good_php_transport p5_04312 p4_0132 RUPResearch.KernelBase.u2099722 a45097156618 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a42949672970 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42949672970 a42949672970 ((4,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a42949672970 a457961414810 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457961414810) ((4,3),true) ((4,3),true) (good_php_transport p5_40123 p4_0123 RUPResearch.KernelBase.u689889647210 a457961414810 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a42949672970 a664119844970 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664119844970) ((4,2),true) ((4,2),true) (good_php_transport p5_04123 p4_0123 RUPResearch.KernelBase.u689889647210 a664119844970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a2684354720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,2),false),((3,3),false)}

def a2684355232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,0),false),((3,2),false),((3,3),false)}

def a2684356768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,1),false),((3,2),false),((3,3),false)}

def a2684362912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((3,2),false),((3,3),false)}

def a2684387488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((3,2),false),((3,3),false)}

def a2684485792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false),((3,2),false),((3,3),false)}

def a2684879008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((3,2),false),((3,3),false)}

def a2686451872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((3,2),false),((3,3),false)}

def a2692743328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,3),false),((3,2),false),((3,3),false)}

def a11274289312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,2),false),((3,3),false),((4,0),false)}

def a37044093088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a45735348905 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45785680550 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a140123308192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,2),false),((3,3),false),((4,2),false)}

def a552440168608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,2),false),((3,3),false),((4,3),false)}

theorem r24 : RobS (insert first (PHP 5 4)) 1 (↑a2684354720 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2684354720 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2684354720 a45785680550 (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785680550) ((2,3),true) ((4,2),true) (good_php_transport p5_03124 p4_2301 RUPResearch.KernelBase.u689889647210 a45785680550 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2684354720 a45785680550 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785680550) ((2,3),true) ((4,2),true) (good_php_transport p5_03124 p4_2301 RUPResearch.KernelBase.u689889647210 a45785680550 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a45735348905 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45735348905) ((2,3),true) ((4,2),true) (good_php_transport p5_30124 p4_2301 RUPResearch.KernelBase.u689889647210 a45735348905 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a2684354720 ((0,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2684354720 a2684354720 ((0,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2684354720 a2684355232 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2684355232) ((2,3),true) ((4,1),true) (good_php_transport p5_03124 p4_2301 RUPResearch.KernelBase.u2099722 a2684355232 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a2684356768 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2684356768) ((2,3),true) ((4,1),true) (good_php_transport p5_03124 p4_2310 RUPResearch.KernelBase.u2099722 a2684356768 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a2684362912 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2684362912) ((2,3),true) ((4,1),true) (good_php_transport p5_03124 p4_2301 RUPResearch.KernelBase.u133642 a2684362912 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a2684387488 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2684387488) ((2,3),true) ((4,1),true) (good_php_transport p5_03124 p4_3201 RUPResearch.KernelBase.u133642 a2684387488 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a2684485792 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2684485792) ((2,3),true) ((4,1),true) (good_php_transport p5_03214 p4_2301 RUPResearch.KernelBase.u2099722 a2684485792 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a2684879008 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2684879008) ((2,3),true) ((4,1),true) (good_php_transport p5_03214 p4_2310 RUPResearch.KernelBase.u2099722 a2684879008 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a2686451872 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2686451872) ((2,3),true) ((4,1),true) (good_php_transport p5_03214 p4_2301 RUPResearch.KernelBase.u133642 a2686451872 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a2692743328 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2692743328) ((4,1),true) ((4,2),true) (good_php_transport p5_03214 p4_3201 RUPResearch.KernelBase.u133642 a2692743328 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a45735348905 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45735348905) ((2,3),true) ((4,2),true) (good_php_transport p5_30124 p4_2301 RUPResearch.KernelBase.u689889647210 a45735348905 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a45785680550 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785680550) ((2,3),true) ((4,2),true) (good_php_transport p5_03124 p4_2301 RUPResearch.KernelBase.u689889647210 a45785680550 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a2684354720 ((3,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2684354720 a2684354720 ((3,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2684354720 a11274289312 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11274289312) ((2,3),true) ((4,1),true) (good_php_transport p5_03412 p4_2301 RUPResearch.KernelBase.u2099722 a11274289312 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a37044093088 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37044093088) ((2,3),true) ((4,2),true) (good_php_transport p5_03412 p4_2310 RUPResearch.KernelBase.u2099722 a37044093088 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a140123308192 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140123308192) ((2,3),true) ((4,1),true) (good_php_transport p5_03412 p4_2301 RUPResearch.KernelBase.u133642 a140123308192 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a552440168608 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552440168608) ((2,3),true) ((4,1),true) (good_php_transport p5_03412 p4_3201 RUPResearch.KernelBase.u133642 a552440168608 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

def a2281701512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((3,3),false)}

def a2281702024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((3,1),false),((3,3),false)}

def a2281703560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((3,1),false),((3,3),false)}

def a2281709704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((3,1),false),((3,3),false)}

def a2281734280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((3,1),false),((3,3),false)}

def a2281832584 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((3,1),false),((3,3),false)}

def a2282225800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((3,1),false),((3,3),false)}

def a2283798664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((3,1),false),((3,3),false)}

def a2290090120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((3,1),false),((3,3),false)}

def a10871636104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((3,3),false),((4,0),false)}

def a36641439880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((3,3),false),((4,1),false)}

def a139720654984 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((3,3),false),((4,2),false)}

def a148614816425 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),false),((4,2),false)}

def a148866474650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a552037515400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false),((3,3),false),((4,3),false)}

theorem r25 : RobS (insert first (PHP 5 4)) 1 (↑a2281701512 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2281701512 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2281701512 a148866474650 (by decide +kernel) (good_php_insert_witness (C := first) (U := a148866474650) ((2,3),true) ((4,1),true) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u689889647210 a148866474650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2281701512 a148866474650 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148866474650) ((2,3),true) ((4,1),true) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u689889647210 a148866474650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2281701512 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701512 a148614816425 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148614816425) ((3,2),true) ((3,2),true) (good_php_transport p5_30124 p4_1302 RUPResearch.KernelBase.u689889647210 a148614816425 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2281701512 ((0,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701512 a2281702024 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2281702024) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u2099722 a2281702024 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2281703560 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2281703560) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u133642 a2281703560 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2281709704 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2281709704) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_1320 RUPResearch.KernelBase.u2099722 a2281709704 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2281734280 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2281734280) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_3102 RUPResearch.KernelBase.u133642 a2281734280 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2281832584 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2281832584) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_1302 RUPResearch.KernelBase.u2099722 a2281832584 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2282225800 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2282225800) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_1302 RUPResearch.KernelBase.u133642 a2282225800 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2283798664 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2283798664) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_1320 RUPResearch.KernelBase.u2099722 a2283798664 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2290090120 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2290090120) ((3,2),true) ((4,1),true) (good_php_transport p5_03214 p4_3102 RUPResearch.KernelBase.u133642 a2290090120 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a148614816425 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148614816425) ((3,2),true) ((3,2),true) (good_php_transport p5_30124 p4_1302 RUPResearch.KernelBase.u689889647210 a148614816425 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2281701512 ((3,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701512 a148866474650 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148866474650) ((2,3),true) ((4,1),true) (good_php_transport p5_03124 p4_1302 RUPResearch.KernelBase.u689889647210 a148866474650 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a2281701512 ((3,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2281701512 a10871636104 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10871636104) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_1302 RUPResearch.KernelBase.u2099722 a10871636104 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a36641439880 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36641439880) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_1302 RUPResearch.KernelBase.u133642 a36641439880 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a139720654984 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139720654984) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_1320 RUPResearch.KernelBase.u2099722 a139720654984 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2281701512 a552037515400 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552037515400) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_3102 RUPResearch.KernelBase.u133642 a552037515400 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

def a2181038210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((3,3),false)}

def a2181038722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((3,0),false),((3,3),false)}

def a2181040258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((3,0),false),((3,3),false)}

def a2181046402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((3,0),false),((3,3),false)}

def a2181070978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((3,0),false),((3,3),false)}

def a2181169282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((3,0),false),((3,3),false)}

def a2181562498 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((3,0),false),((3,3),false)}

def a2183135362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((3,0),false),((3,3),false)}

def a2189426818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((3,0),false),((3,3),false)}

def a10770972802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((3,3),false),((4,0),false)}

def a36540776578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((3,3),false),((4,1),false)}

def a139619991682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((3,3),false),((4,2),false)}

def a174385014950 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,1),false),((4,2),false)}

def a174586341530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a551936852098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((3,3),false),((4,3),false)}

theorem r26 : RobS (insert first (PHP 5 4)) 1 (↑a2181038210 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2181038210 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2181038210 a174586341530 (by decide +kernel) (good_php_insert_witness (C := first) (U := a174586341530) ((2,3),true) ((4,3),true) (good_php_transport p5_03124 p4_0312 RUPResearch.KernelBase.u689889647210 a174586341530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2181038210 a2181038210 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038210 a174586341530 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174586341530) ((2,3),true) ((4,3),true) (good_php_transport p5_03124 p4_0312 RUPResearch.KernelBase.u689889647210 a174586341530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a174385014950 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174385014950) ((3,2),true) ((3,2),true) (good_php_transport p5_30124 p4_0312 RUPResearch.KernelBase.u689889647210 a174385014950 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2181038210 ((0,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038210 a2181038722 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2181038722) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_0312 RUPResearch.KernelBase.u133642 a2181038722 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2181040258 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2181040258) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_0312 RUPResearch.KernelBase.u2099722 a2181040258 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2181046402 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2181046402) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_0321 RUPResearch.KernelBase.u2099722 a2181046402 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2181070978 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2181070978) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_3012 RUPResearch.KernelBase.u133642 a2181070978 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2181169282 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2181169282) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_0312 RUPResearch.KernelBase.u133642 a2181169282 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2181562498 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2181562498) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_0312 RUPResearch.KernelBase.u2099722 a2181562498 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2183135362 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2183135362) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_0321 RUPResearch.KernelBase.u2099722 a2183135362 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2189426818 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189426818) ((3,2),true) ((4,1),true) (good_php_transport p5_03214 p4_3012 RUPResearch.KernelBase.u133642 a2189426818 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2181038210 ((3,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038210 a174385014950 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174385014950) ((3,2),true) ((3,2),true) (good_php_transport p5_30124 p4_0312 RUPResearch.KernelBase.u689889647210 a174385014950 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a174586341530 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174586341530) ((2,3),true) ((4,3),true) (good_php_transport p5_03124 p4_0312 RUPResearch.KernelBase.u689889647210 a174586341530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2181038210 ((3,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038210 a10770972802 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10770972802) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_0312 RUPResearch.KernelBase.u133642 a10770972802 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a36540776578 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36540776578) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_0312 RUPResearch.KernelBase.u2099722 a36540776578 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a139619991682 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139619991682) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_0321 RUPResearch.KernelBase.u2099722 a139619991682 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a551936852098 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551936852098) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_3012 RUPResearch.KernelBase.u133642 a551936852098 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

def a671088680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((3,2),false)}

def a671089192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((3,1),false),((3,2),false)}

def a671090728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((3,1),false),((3,2),false)}

def a671096872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((3,1),false),((3,2),false)}

def a671121448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((3,1),false),((3,2),false)}

def a671219752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((3,1),false),((3,2),false)}

def a671612968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((3,1),false),((3,2),false)}

def a673185832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((3,1),false),((3,2),false)}

def a679477288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false),((3,1),false),((3,2),false)}

def a9261023272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((3,2),false),((4,0),false)}

def a35030827048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((3,2),false),((4,1),false)}

def a138110042152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((3,2),false),((4,2),false)}

def a550426902568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((3,2),false),((4,3),false)}

def a560132686505 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,0),false),((4,3),false)}

def a561189651050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

theorem r27 : RobS (insert first (PHP 5 4)) 1 (↑a671088680 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a671088680 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a671088680 a561189651050 (by decide +kernel) (good_php_insert_witness (C := first) (U := a561189651050) ((4,1),true) ((4,2),true) (good_php_transport p5_03124 p4_1203 RUPResearch.KernelBase.u689889647210 a561189651050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a671088680 a561189651050 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561189651050) ((4,1),true) ((4,2),true) (good_php_transport p5_03124 p4_1203 RUPResearch.KernelBase.u689889647210 a561189651050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a671088680 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088680 a671088680 ((0,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088680 a560132686505 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560132686505) ((3,3),true) ((3,3),true) (good_php_transport p5_30124 p4_1203 RUPResearch.KernelBase.u689889647210 a560132686505 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a671089192 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a671089192) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_1203 RUPResearch.KernelBase.u2099722 a671089192 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a671090728 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a671090728) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_1203 RUPResearch.KernelBase.u133642 a671090728 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a671096872 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a671096872) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_2103 RUPResearch.KernelBase.u133642 a671096872 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a671121448 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a671121448) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_1230 RUPResearch.KernelBase.u2099722 a671121448 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a671219752 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a671219752) ((2,3),true) ((3,3),true) (good_php_transport p5_03214 p4_1203 RUPResearch.KernelBase.u2099722 a671219752 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a671612968 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a671612968) ((2,3),true) ((3,3),true) (good_php_transport p5_03214 p4_1203 RUPResearch.KernelBase.u133642 a671612968 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a673185832 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a673185832) ((2,3),true) ((3,3),true) (good_php_transport p5_03214 p4_2103 RUPResearch.KernelBase.u133642 a673185832 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a679477288 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a679477288) ((3,3),true) ((4,1),true) (good_php_transport p5_03214 p4_1230 RUPResearch.KernelBase.u2099722 a679477288 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a560132686505 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560132686505) ((3,3),true) ((3,3),true) (good_php_transport p5_30124 p4_1203 RUPResearch.KernelBase.u689889647210 a560132686505 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a671088680 ((3,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088680 a671088680 ((3,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088680 a561189651050 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561189651050) ((4,1),true) ((4,2),true) (good_php_transport p5_03124 p4_1203 RUPResearch.KernelBase.u689889647210 a561189651050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a9261023272 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9261023272) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_1203 RUPResearch.KernelBase.u2099722 a9261023272 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a35030827048 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35030827048) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_1203 RUPResearch.KernelBase.u133642 a35030827048 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a138110042152 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138110042152) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_2103 RUPResearch.KernelBase.u133642 a138110042152 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a550426902568 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550426902568) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_1230 RUPResearch.KernelBase.u2099722 a550426902568 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

def a570425378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,0),false),((3,2),false)}

def a570425890 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((3,0),false),((3,2),false)}

def a570427426 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((3,0),false),((3,2),false)}

def a570433570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((3,0),false),((3,2),false)}

def a570458146 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((3,0),false),((3,2),false)}

def a570556450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((3,0),false),((3,2),false)}

def a570949666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((3,0),false),((3,2),false)}

def a572522530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,2),false),((3,0),false),((3,2),false)}

def a578813986 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,3),false),((3,0),false),((3,2),false)}

def a9160359970 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,0),false),((3,2),false),((4,0),false)}

def a34930163746 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,0),false),((3,2),false),((4,1),false)}

def a138009378850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,0),false),((3,2),false),((4,2),false)}

def a550326239266 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,0),false),((3,2),false),((4,3),false)}

def a585902885030 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,3),false),((2,1),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,1),false),((4,3),false)}

theorem r28 : RobS (insert first (PHP 5 4)) 1 (↑a570425378 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a570425378 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a570425378 a585902885030 (by decide +kernel) (good_php_insert_witness (C := first) (U := a585902885030) ((3,3),true) ((3,3),true) (good_php_transport p5_30124 p4_0213 RUPResearch.KernelBase.u689889647210 a585902885030 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a570425378 a570425378 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a570425378 a585902885030 ((0,1),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a585902885030) ((3,3),true) ((3,3),true) (good_php_transport p5_30124 p4_0213 RUPResearch.KernelBase.u689889647210 a585902885030 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a570425378 ((0,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a570425378 a585902885030 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a585902885030) ((3,3),true) ((3,3),true) (good_php_transport p5_30124 p4_0213 RUPResearch.KernelBase.u689889647210 a585902885030 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a570425890 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a570425890) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_0213 RUPResearch.KernelBase.u133642 a570425890 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a570427426 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a570427426) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_0213 RUPResearch.KernelBase.u2099722 a570427426 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a570433570 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a570433570) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_2013 RUPResearch.KernelBase.u133642 a570433570 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a570458146 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a570458146) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_0231 RUPResearch.KernelBase.u2099722 a570458146 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a570556450 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a570556450) ((2,3),true) ((3,3),true) (good_php_transport p5_03214 p4_0213 RUPResearch.KernelBase.u133642 a570556450 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a570949666 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a570949666) ((2,3),true) ((3,3),true) (good_php_transport p5_03214 p4_0213 RUPResearch.KernelBase.u2099722 a570949666 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a572522530 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a572522530) ((2,3),true) ((3,3),true) (good_php_transport p5_03214 p4_2013 RUPResearch.KernelBase.u133642 a572522530 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a578813986 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a578813986) ((3,3),true) ((4,1),true) (good_php_transport p5_03214 p4_0231 RUPResearch.KernelBase.u2099722 a578813986 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a570425378 ((3,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a570425378 a585902885030 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a585902885030) ((3,3),true) ((3,3),true) (good_php_transport p5_30124 p4_0213 RUPResearch.KernelBase.u689889647210 a585902885030 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a570425378 ((3,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a570425378 a585902885030 ((3,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a585902885030) ((3,3),true) ((3,3),true) (good_php_transport p5_30124 p4_0213 RUPResearch.KernelBase.u689889647210 a585902885030 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a9160359970 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9160359970) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_0213 RUPResearch.KernelBase.u133642 a9160359970 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a34930163746 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34930163746) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_0213 RUPResearch.KernelBase.u2099722 a34930163746 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a138009378850 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138009378850) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_2013 RUPResearch.KernelBase.u133642 a138009378850 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a550326239266 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550326239266) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_0231 RUPResearch.KernelBase.u2099722 a550326239266 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

def a167772170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((3,1),false)}

def a167772682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((3,0),false),((3,1),false)}

def a167774218 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((3,0),false),((3,1),false)}

def a167780362 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((3,0),false),((3,1),false)}

def a167804938 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((3,0),false),((3,1),false)}

def a167903242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((3,0),false),((3,1),false)}

def a168296458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,1),false),((3,0),false),((3,1),false)}

def a169869322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((3,0),false),((3,1),false)}

def a176160778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,3),false),((3,0),false),((3,1),false)}

def a8757706762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((3,1),false),((4,0),false)}

def a34527510538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((3,1),false),((4,1),false)}

def a137606725642 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((3,1),false),((4,2),false)}

def a549923586058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((3,1),false),((4,3),false)}

def a688983679130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,2),false),((4,3),false)}

def a689788985450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,2),false),((4,3),false)}

theorem r29 : RobS (insert first (PHP 5 4)) 1 (↑a167772170 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a167772170 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a167772170 a689788985450 (by decide +kernel) (good_php_insert_witness (C := first) (U := a689788985450) ((3,2),true) ((3,2),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u689889647210 a689788985450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a167772170 a167772170 ((0,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772170 a167772170 ((0,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772170 a689788985450 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689788985450) ((3,2),true) ((3,2),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u689889647210 a689788985450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a688983679130 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983679130) ((3,3),true) ((3,3),true) (good_php_transport p5_30124 p4_0123 RUPResearch.KernelBase.u689889647210 a688983679130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a167772682 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a167772682) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u133642 a167772682 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a167774218 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a167774218) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_1023 RUPResearch.KernelBase.u133642 a167774218 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a167780362 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a167780362) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u2099722 a167780362 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a167804938 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a167804938) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_0132 RUPResearch.KernelBase.u2099722 a167804938 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a167903242 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a167903242) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_0123 RUPResearch.KernelBase.u133642 a167903242 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a168296458 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a168296458) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_1023 RUPResearch.KernelBase.u133642 a168296458 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a169869322 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a169869322) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_0123 RUPResearch.KernelBase.u2099722 a169869322 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a176160778 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a176160778) ((3,2),true) ((3,3),true) (good_php_transport p5_03214 p4_0132 RUPResearch.KernelBase.u2099722 a176160778 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a167772170 ((3,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772170 a167772170 ((3,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772170 a688983679130 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983679130) ((3,3),true) ((3,3),true) (good_php_transport p5_30124 p4_0123 RUPResearch.KernelBase.u689889647210 a688983679130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a689788985450 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689788985450) ((3,2),true) ((3,2),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u689889647210 a689788985450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a8757706762 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757706762) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u133642 a8757706762 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a34527510538 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34527510538) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_1023 RUPResearch.KernelBase.u133642 a34527510538 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a137606725642 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137606725642) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u2099722 a137606725642 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a549923586058 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549923586058) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_0132 RUPResearch.KernelBase.u2099722 a549923586058 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

def a8726249600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,1),false),((4,0),false)}

def a8726249602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((3,1),false),((4,0),false)}

def a8726249608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((3,1),false),((4,0),false)}

def a8726249632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((3,1),false),((4,0),false)}

def a8726250112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,2),false),((3,1),false),((4,0),false)}

def a8726251648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,2),false),((3,1),false),((4,0),false)}

def a8726257792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,2),false),((3,1),false),((4,0),false)}

def a8726282368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,2),false),((3,1),false),((4,0),false)}

def a8726380672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,2),false),((3,1),false),((4,0),false)}

def a8726773888 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false),((3,1),false),((4,0),false)}

def a8734638208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((2,3),false),((3,1),false),((4,0),false)}

def a8759804032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,0),false),((3,1),false),((4,0),false)}

def a9263120512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false)}

def a10873733248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,1),false),((3,3),false),((4,0),false)}

def a43085987968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,1),false),((4,0),false),((4,1),false)}

def a146165203072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,1),false),((4,0),false),((4,2),false)}

def a558482063488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,1),false),((4,0),false),((4,3),false)}

theorem r30 : RobS (insert first (PHP 5 4)) 1 (↑a8726249600 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8726249600 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8726249600 a8726249602 (by decide +kernel) (good_php_insert_witness (C := first) (U := a8726249602) ((2,3),true) ((3,2),true) (good_php_transport p5_04321 p4_0312 RUPResearch.KernelBase.u2149581322 a8726249602 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8726249600 a8726249602 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8726249602) ((2,3),true) ((3,2),true) (good_php_transport p5_04321 p4_0312 RUPResearch.KernelBase.u2149581322 a8726249602 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a8726249608 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8726249608) ((2,3),true) ((3,2),true) (good_php_transport p5_03421 p4_1302 RUPResearch.KernelBase.u2149581322 a8726249608 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a8726249632 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8726249632) ((2,3),true) ((3,2),true) (good_php_transport p5_02431 p4_2301 RUPResearch.KernelBase.u2149581322 a8726249632 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a8726249600 ((0,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8726249600 a8726250112 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8726250112) ((2,3),true) ((3,2),true) (good_php_transport p5_14320 p4_0123 RUPResearch.KernelBase.u550293209602 a8726250112 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a8726251648 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8726251648) ((2,3),true) ((3,2),true) (good_php_transport p5_13420 p4_1023 RUPResearch.KernelBase.u550293209602 a8726251648 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a8726257792 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8726257792) ((2,3),true) ((3,2),true) (good_php_transport p5_12430 p4_2013 RUPResearch.KernelBase.u550293209602 a8726257792 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a8726282368 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8726282368) ((2,3),true) ((3,2),true) (good_php_transport p5_01432 p4_3012 RUPResearch.KernelBase.u550293209602 a8726282368 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a8726380672 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8726380672) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_0213 RUPResearch.KernelBase.u2149581322 a8726380672 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a8726773888 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8726773888) ((2,3),true) ((3,2),true) (good_php_transport p5_23401 p4_1203 RUPResearch.KernelBase.u2149581322 a8726773888 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a8726249600 ((2,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8726249600 a8734638208 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8734638208) ((3,2),true) ((3,3),true) (good_php_transport p5_20431 p4_3201 RUPResearch.KernelBase.u2149581322 a8734638208 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a8759804032 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8759804032) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_0123 RUPResearch.KernelBase.u2149581322 a8759804032 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a8726249600 ((3,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8726249600 a9263120512 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9263120512) ((2,3),true) ((3,3),true) (good_php_transport p5_32401 p4_2103 RUPResearch.KernelBase.u2149581322 a9263120512 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a10873733248 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10873733248) ((2,3),true) ((3,2),true) (good_php_transport p5_30421 p4_3102 RUPResearch.KernelBase.u2149581322 a10873733248 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a8726249600 ((4,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8726249600 a43085987968 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43085987968) ((2,3),true) ((3,2),true) (good_php_transport p5_43201 p4_1023 RUPResearch.KernelBase.u2149581322 a43085987968 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a146165203072 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146165203072) ((2,3),true) ((3,2),true) (good_php_transport p5_42301 p4_2013 RUPResearch.KernelBase.u2149581322 a146165203072 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a558482063488 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558482063488) ((2,3),true) ((3,2),true) (good_php_transport p5_40321 p4_3012 RUPResearch.KernelBase.u2149581322 a558482063488 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a34395390080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,0),false),((4,1),false)}

def a34395390082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((3,0),false),((4,1),false)}

def a34395390088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((3,0),false),((4,1),false)}

def a34395390112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((3,0),false),((4,1),false)}

def a34395390592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,2),false),((3,0),false),((4,1),false)}

def a34395392128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,2),false),((3,0),false),((4,1),false)}

def a34395398272 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,2),false),((3,0),false),((4,1),false)}

def a34395422848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,2),false),((3,0),false),((4,1),false)}

def a34395521152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,2),false),((3,0),false),((4,1),false)}

def a34395914368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false),((3,0),false),((4,1),false)}

def a34403778688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((2,3),false),((3,0),false),((4,1),false)}

def a34529607808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,0),false),((3,1),false),((4,1),false)}

def a34932260992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,0),false),((3,2),false),((4,1),false)}

def a36542873728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,0),false),((3,3),false),((4,1),false)}

def a42985324672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,0),false),((4,0),false),((4,1),false)}

def a171834343552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,0),false),((4,1),false),((4,2),false)}

def a584151203968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,2),false),((3,0),false),((4,1),false),((4,3),false)}

theorem r31 : RobS (insert first (PHP 5 4)) 1 (↑a34395390080 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a34395390080 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34395390080 a34395390082 (by decide +kernel) (good_php_insert_witness (C := first) (U := a34395390082) ((2,3),true) ((3,2),true) (good_php_transport p5_03421 p4_0312 RUPResearch.KernelBase.u2149581322 a34395390082 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34395390080 a34395390082 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34395390082) ((2,3),true) ((3,2),true) (good_php_transport p5_03421 p4_0312 RUPResearch.KernelBase.u2149581322 a34395390082 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34395390080 a34395390088 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34395390088) ((2,3),true) ((3,2),true) (good_php_transport p5_04321 p4_1302 RUPResearch.KernelBase.u2149581322 a34395390088 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34395390080 a34395390112 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34395390112) ((2,3),true) ((3,2),true) (good_php_transport p5_02341 p4_2301 RUPResearch.KernelBase.u2149581322 a34395390112 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34395390080 a34395390080 ((0,3),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34395390080 a34395390592 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34395390592) ((2,3),true) ((3,2),true) (good_php_transport p5_13420 p4_0123 RUPResearch.KernelBase.u550293209602 a34395390592 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34395390080 a34395392128 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34395392128) ((2,3),true) ((3,2),true) (good_php_transport p5_14320 p4_1023 RUPResearch.KernelBase.u550293209602 a34395392128 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34395390080 a34395398272 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34395398272) ((2,3),true) ((3,2),true) (good_php_transport p5_12340 p4_2013 RUPResearch.KernelBase.u550293209602 a34395398272 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34395390080 a34395422848 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34395422848) ((2,3),true) ((3,2),true) (good_php_transport p5_01342 p4_3012 RUPResearch.KernelBase.u550293209602 a34395422848 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34395390080 a34395521152 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34395521152) ((2,3),true) ((3,2),true) (good_php_transport p5_23401 p4_0213 RUPResearch.KernelBase.u2149581322 a34395521152 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34395390080 a34395914368 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34395914368) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_1203 RUPResearch.KernelBase.u2149581322 a34395914368 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34395390080 a34395390080 ((2,2),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34395390080 a34403778688 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34403778688) ((3,2),true) ((3,3),true) (good_php_transport p5_20341 p4_3201 RUPResearch.KernelBase.u2149581322 a34403778688 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34395390080 a34395390080 ((3,0),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34395390080 a34529607808 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34529607808) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_1023 RUPResearch.KernelBase.u2149581322 a34529607808 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34395390080 a34932260992 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34932260992) ((2,3),true) ((3,3),true) (good_php_transport p5_32401 p4_2013 RUPResearch.KernelBase.u2149581322 a34932260992 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34395390080 a36542873728 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36542873728) ((2,3),true) ((3,2),true) (good_php_transport p5_30421 p4_3012 RUPResearch.KernelBase.u2149581322 a36542873728 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34395390080 a42985324672 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42985324672) ((2,3),true) ((3,2),true) (good_php_transport p5_43201 p4_0123 RUPResearch.KernelBase.u2149581322 a42985324672 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34395390080 a34395390080 ((4,1),false) (by decide +kernel) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34395390080 a171834343552 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171834343552) ((2,3),true) ((3,2),true) (good_php_transport p5_42301 p4_2103 RUPResearch.KernelBase.u2149581322 a171834343552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a34395390080 a584151203968 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584151203968) ((2,3),true) ((3,2),true) (good_php_transport p5_40321 p4_3102 RUPResearch.KernelBase.u2149581322 a584151203968 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

#print axioms r31

end RUPResearch.KernelDominance6
