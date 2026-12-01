import KernelDominance6Node4

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a174584236040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a174584236042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a174584236072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a174584236168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a174584236552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a174584244232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a174584268808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a174584367112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a174586333192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((2,2),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

def a449470564488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((2,1),false),((2,3),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r80 : RobS (insert first (PHP 5 4)) 1 (↑a174584236040 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a174584236040 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a174584236040 a174584236042 (by decide +kernel) (good_php_insert_witness (C := first) (U := a174584236042) ((2,3),true) ((4,3),true) (good_php_transport p5_30412 p4_0231 RUPResearch.KernelBase.u551912243818 a174584236042 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a174584236040 a174584236042 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174584236042) ((2,3),true) ((4,3),true) (good_php_transport p5_30412 p4_0231 RUPResearch.KernelBase.u551912243818 a174584236042 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a174584236040 a174584236040 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a174584236040 a174584236072 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174584236072) ((2,3),true) ((4,3),true) (good_php_transport p5_30412 p4_2031 RUPResearch.KernelBase.u551911850602 a174584236072 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a174584236040 a174584236168 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174584236168) ((2,3),true) ((4,3),true) (good_php_transport p5_34012 p4_2301 RUPResearch.KernelBase.u551912243818 a174584236168 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a174584236040 a174584236552 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174584236552) ((2,3),true) ((4,3),true) (good_php_transport p5_31402 p4_0231 RUPResearch.KernelBase.u551912243818 a174584236552 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a174584236040 a174584236040 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a174584236040 a174584244232 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174584244232) ((2,3),true) ((4,3),true) (good_php_transport p5_31402 p4_2031 RUPResearch.KernelBase.u551911850602 a174584244232 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a174584236040 a174584268808 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174584268808) ((2,3),true) ((4,3),true) (good_php_transport p5_34102 p4_2301 RUPResearch.KernelBase.u551912243818 a174584268808 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a174584236040 a174584367112 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174584367112) ((2,3),true) ((4,3),true) (good_php_transport p5_32401 p4_0231 RUPResearch.KernelBase.u551912243818 a174584367112 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a174584236040 a174584236040 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a174584236040 a174586333192 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174586333192) ((2,3),true) ((4,3),true) (good_php_transport p5_32401 p4_2031 RUPResearch.KernelBase.u551911850602 a174586333192 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a174584236040 a449470564488 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a449470564488) ((4,3),true) ((4,3),true) (good_php_transport p5_30142 p4_3021 u561055433322 a449470564488 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a174584236040 a174584236040 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a174584236040 a174584236040 ((3,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a174584236040 a174584236040 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a174584236040 a174584236040 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a174584236040 a458060499080 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a458060499080) ((4,3),true) ((4,3),true) (good_php_transport p5_43012 p4_0213 RUPResearch.KernelBase.u689889647210 a458060499080 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a174584236040 a174584236040 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a174584236040 a174584236040 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a174584236040 a449470564488 ((4,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a449470564488) ((4,3),true) ((4,3),true) (good_php_transport p5_30142 p4_3021 u561055433322 a449470564488 (by decide +kernel) good561055433322) (by decide +kernel)))

def a561181229570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a561181229578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a561181229602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a561181229698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a561181231618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a561181237762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a561181262338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a561181753858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a561183326722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

def a561189618178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

theorem r81 : RobS (insert first (PHP 5 4)) 1 (↑a561181229570 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a561181229570 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a561181229570 a561181229578 (by decide +kernel) (good_php_insert_witness (C := first) (U := a561181229578) ((2,3),true) ((4,1),true) (good_php_transport p5_30412 p4_1320 RUPResearch.KernelBase.u551912243818 a561181229578 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a561181229570 a561181229570 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a561181229570 a561181229578 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561181229578) ((2,3),true) ((4,1),true) (good_php_transport p5_30412 p4_1320 RUPResearch.KernelBase.u551912243818 a561181229578 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a561181229570 a561181229602 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561181229602) ((2,3),true) ((4,1),true) (good_php_transport p5_30412 p4_2310 RUPResearch.KernelBase.u551912243818 a561181229602 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a561181229570 a561181229698 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561181229698) ((2,3),true) ((4,1),true) (good_php_transport p5_30412 p4_3120 RUPResearch.KernelBase.u551911850602 a561181229698 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a561181229570 a561181229570 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a561181229570 a561181231618 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561181231618) ((2,3),true) ((4,1),true) (good_php_transport p5_31402 p4_1320 RUPResearch.KernelBase.u551912243818 a561181231618 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a561181229570 a561181237762 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561181237762) ((2,3),true) ((4,1),true) (good_php_transport p5_31402 p4_2310 RUPResearch.KernelBase.u551912243818 a561181237762 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a561181229570 a561181262338 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561181262338) ((2,3),true) ((4,1),true) (good_php_transport p5_31402 p4_3120 RUPResearch.KernelBase.u551911850602 a561181262338 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a561181229570 a561181229570 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a561181229570 a561181753858 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561181753858) ((2,3),true) ((4,1),true) (good_php_transport p5_32401 p4_1320 RUPResearch.KernelBase.u551912243818 a561181753858 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a561181229570 a561183326722 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561183326722) ((2,3),true) ((4,1),true) (good_php_transport p5_32401 p4_2310 RUPResearch.KernelBase.u551912243818 a561183326722 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a561181229570 a561189618178 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561189618178) ((4,1),true) ((4,2),true) (good_php_transport p5_32401 p4_3120 RUPResearch.KernelBase.u551911850602 a561189618178 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inr (branch_weaken a561181229570 a561181229570 ((3,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a561181229570 a561181229570 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a561181229570 a561181229570 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a561181229570 a561181229570 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a561181229570 a561181229570 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a561181229570 a664262550050 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664262550050) ((4,2),true) ((4,2),true) (good_php_transport p5_43012 p4_1302 RUPResearch.KernelBase.u689889647210 a664262550050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a561181229570 a715800578570 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715800578570) ((4,1),true) ((4,1),true) (good_php_transport p5_43012 p4_2301 RUPResearch.KernelBase.u689889647210 a715800578570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a561181229570 a561181229570 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a726017376770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a726017376778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a726017376802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a726017376898 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a726017378818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a726017384962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a726017409538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a726017901058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a726019473922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,2),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a726025765378 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,3),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r82 : RobS (insert first (PHP 5 4)) 1 (↑a726017376770 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a726017376770 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a726017376770 a726017376778 (by decide +kernel) (good_php_insert_witness (C := first) (U := a726017376778) ((2,3),true) ((3,2),true) (good_php_transport p5_40312 p4_1230 RUPResearch.KernelBase.u551911850602 a726017376778 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a726017376770 a726017376770 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a726017376770 a726017376778 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726017376778) ((2,3),true) ((3,2),true) (good_php_transport p5_40312 p4_1230 RUPResearch.KernelBase.u551911850602 a726017376778 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a726017376770 a726017376802 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726017376802) ((2,3),true) ((3,2),true) (good_php_transport p5_43012 p4_1230 RUPResearch.KernelBase.u551912243818 a726017376802 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a726017376770 a726017376898 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726017376898) ((2,3),true) ((3,2),true) (good_php_transport p5_43012 p4_1320 RUPResearch.KernelBase.u551912243818 a726017376898 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a726017376770 a726017376770 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a726017376770 a726017378818 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726017378818) ((2,3),true) ((3,2),true) (good_php_transport p5_41302 p4_1230 RUPResearch.KernelBase.u551911850602 a726017378818 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a726017376770 a726017384962 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726017384962) ((2,3),true) ((3,2),true) (good_php_transport p5_43102 p4_1230 RUPResearch.KernelBase.u551912243818 a726017384962 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a726017376770 a726017409538 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726017409538) ((2,3),true) ((3,2),true) (good_php_transport p5_43102 p4_1320 RUPResearch.KernelBase.u551912243818 a726017409538 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a726017376770 a726017376770 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a726017376770 a726017901058 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726017901058) ((2,3),true) ((3,2),true) (good_php_transport p5_42301 p4_1230 RUPResearch.KernelBase.u551911850602 a726017901058 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a726017376770 a726019473922 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726019473922) ((2,3),true) ((3,2),true) (good_php_transport p5_43201 p4_1230 RUPResearch.KernelBase.u551912243818 a726019473922 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a726017376770 a726025765378 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726025765378) ((3,2),true) ((3,3),true) (good_php_transport p5_43201 p4_1320 RUPResearch.KernelBase.u551912243818 a726025765378 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a726017376770 a726017376770 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a726017376770 a726017376770 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a726017376770 a727636411010 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a727636411010) ((3,3),true) ((3,3),true) (good_php_transport p5_34012 p4_1203 RUPResearch.KernelBase.u689889647210 a727636411010 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a726017376770 a728435401250 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728435401250) ((3,2),true) ((3,2),true) (good_php_transport p5_34012 p4_1302 RUPResearch.KernelBase.u689889647210 a728435401250 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inr (branch_weaken a726017376770 a726017376770 ((4,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a726017376770 a726017376770 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a726017376770 a726017376770 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a726017376770 a726017376770 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a45735217160 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45735217162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45735217192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45735217288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45735217672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45735225352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45735249928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45735348232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45737314312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((2,2),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45743605768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((2,3),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

theorem r83 : RobS (insert first (PHP 5 4)) 1 (↑a45735217160 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a45735217160 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a45735217160 a45735217162 (by decide +kernel) (good_php_insert_witness (C := first) (U := a45735217162) ((2,3),true) ((4,2),true) (good_php_transport p5_30412 p4_0231 RUPResearch.KernelBase.u551911850602 a45735217162 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a45735217160 a45735217162 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45735217162) ((2,3),true) ((4,2),true) (good_php_transport p5_30412 p4_0231 RUPResearch.KernelBase.u551911850602 a45735217162 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45735217160 a45735217160 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45735217160 a45735217192 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45735217192) ((2,3),true) ((4,2),true) (good_php_transport p5_34012 p4_0231 RUPResearch.KernelBase.u551912243818 a45735217192 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45735217160 a45735217288 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45735217288) ((2,3),true) ((4,2),true) (good_php_transport p5_34012 p4_0321 RUPResearch.KernelBase.u551912243818 a45735217288 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45735217160 a45735217672 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45735217672) ((2,3),true) ((4,2),true) (good_php_transport p5_31402 p4_0231 RUPResearch.KernelBase.u551911850602 a45735217672 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45735217160 a45735217160 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45735217160 a45735225352 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45735225352) ((2,3),true) ((4,2),true) (good_php_transport p5_34102 p4_0231 RUPResearch.KernelBase.u551912243818 a45735225352 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45735217160 a45735249928 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45735249928) ((2,3),true) ((4,2),true) (good_php_transport p5_34102 p4_0321 RUPResearch.KernelBase.u551912243818 a45735249928 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45735217160 a45735348232 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45735348232) ((2,3),true) ((4,2),true) (good_php_transport p5_32401 p4_0231 RUPResearch.KernelBase.u551911850602 a45735348232 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45735217160 a45735217160 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45735217160 a45737314312 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45737314312) ((2,3),true) ((4,2),true) (good_php_transport p5_34201 p4_0231 RUPResearch.KernelBase.u551912243818 a45737314312 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45735217160 a45743605768 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45743605768) ((4,2),true) ((4,3),true) (good_php_transport p5_34201 p4_0321 RUPResearch.KernelBase.u551912243818 a45743605768 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45735217160 a45735217160 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a45735217160 a45735217160 ((3,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45735217160 a45735217160 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45735217160 a45735217160 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45735217160 a45735217160 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45735217160 a45735217160 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45735217160 a458060499080 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a458060499080) ((4,3),true) ((4,3),true) (good_php_transport p5_43012 p4_0213 RUPResearch.KernelBase.u689889647210 a458060499080 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45735217160 a664212613160 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664212613160) ((4,2),true) ((4,2),true) (good_php_transport p5_43012 p4_0312 RUPResearch.KernelBase.u689889647210 a664212613160 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a148864369154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a148864369162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a148864369186 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a148864369282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a148864371202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a148864377346 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a148864401922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a148864893442 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a148866466306 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a148872757762 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

theorem r84 : RobS (insert first (PHP 5 4)) 1 (↑a148864369154 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a148864369154 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a148864369154 a148864369162 (by decide +kernel) (good_php_insert_witness (C := first) (U := a148864369162) ((2,3),true) ((4,1),true) (good_php_transport p5_30412 p4_1230 RUPResearch.KernelBase.u551912243818 a148864369162 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a148864369154 a148864369154 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a148864369154 a148864369162 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148864369162) ((2,3),true) ((4,1),true) (good_php_transport p5_30412 p4_1230 RUPResearch.KernelBase.u551912243818 a148864369162 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a148864369154 a148864369186 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148864369186) ((2,3),true) ((4,1),true) (good_php_transport p5_30412 p4_2130 RUPResearch.KernelBase.u551911850602 a148864369186 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a148864369154 a148864369282 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148864369282) ((2,3),true) ((4,1),true) (good_php_transport p5_34012 p4_2310 RUPResearch.KernelBase.u551912243818 a148864369282 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a148864369154 a148864369154 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a148864369154 a148864371202 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148864371202) ((2,3),true) ((4,1),true) (good_php_transport p5_31402 p4_1230 RUPResearch.KernelBase.u551912243818 a148864371202 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a148864369154 a148864377346 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148864377346) ((2,3),true) ((4,1),true) (good_php_transport p5_31402 p4_2130 RUPResearch.KernelBase.u551911850602 a148864377346 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a148864369154 a148864401922 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148864401922) ((2,3),true) ((4,1),true) (good_php_transport p5_34102 p4_2310 RUPResearch.KernelBase.u551912243818 a148864401922 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a148864369154 a148864369154 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a148864369154 a148864893442 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148864893442) ((2,3),true) ((4,1),true) (good_php_transport p5_32401 p4_1230 RUPResearch.KernelBase.u551912243818 a148864893442 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a148864369154 a148866466306 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148866466306) ((2,3),true) ((4,1),true) (good_php_transport p5_32401 p4_2130 RUPResearch.KernelBase.u551911850602 a148866466306 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a148864369154 a148872757762 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148872757762) ((4,1),true) ((4,3),true) (good_php_transport p5_34201 p4_2310 RUPResearch.KernelBase.u551912243818 a148872757762 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inr (branch_weaken a148864369154 a148864369154 ((3,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a148864369154 a148864369154 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a148864369154 a148864369154 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a148864369154 a148864369154 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a148864369154 a148864369154 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a148864369154 a458110435970 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a458110435970) ((4,3),true) ((4,3),true) (good_php_transport p5_43012 p4_1203 RUPResearch.KernelBase.u689889647210 a458110435970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a148864369154 a148864369154 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a148864369154 a715800578570 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a715800578570) ((4,1),true) ((4,1),true) (good_php_transport p5_43012 p4_2301 RUPResearch.KernelBase.u689889647210 a715800578570 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a45785154050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45785154058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45785154082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45785154178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45785156098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45785162242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45785186818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45785678338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45787251202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45793542658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

theorem r85 : RobS (insert first (PHP 5 4)) 1 (↑a45785154050 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a45785154050 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a45785154050 a45785154058 (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785154058) ((2,3),true) ((4,2),true) (good_php_transport p5_30412 p4_1230 RUPResearch.KernelBase.u551911850602 a45785154058 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a45785154050 a45785154050 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45785154050 a45785154058 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785154058) ((2,3),true) ((4,2),true) (good_php_transport p5_30412 p4_1230 RUPResearch.KernelBase.u551911850602 a45785154058 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45785154050 a45785154082 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785154082) ((2,3),true) ((4,2),true) (good_php_transport p5_34012 p4_1230 RUPResearch.KernelBase.u551912243818 a45785154082 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45785154050 a45785154178 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785154178) ((2,3),true) ((4,2),true) (good_php_transport p5_34012 p4_1320 RUPResearch.KernelBase.u551912243818 a45785154178 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45785154050 a45785154050 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45785154050 a45785156098 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785156098) ((2,3),true) ((4,2),true) (good_php_transport p5_31402 p4_1230 RUPResearch.KernelBase.u551911850602 a45785156098 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45785154050 a45785162242 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785162242) ((2,3),true) ((4,2),true) (good_php_transport p5_34102 p4_1230 RUPResearch.KernelBase.u551912243818 a45785162242 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45785154050 a45785186818 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785186818) ((2,3),true) ((4,2),true) (good_php_transport p5_34102 p4_1320 RUPResearch.KernelBase.u551912243818 a45785186818 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45785154050 a45785154050 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45785154050 a45785678338 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785678338) ((2,3),true) ((4,2),true) (good_php_transport p5_32401 p4_1230 RUPResearch.KernelBase.u551911850602 a45785678338 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45785154050 a45787251202 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45787251202) ((2,3),true) ((4,2),true) (good_php_transport p5_34201 p4_1230 RUPResearch.KernelBase.u551912243818 a45787251202 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45785154050 a45793542658 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45793542658) ((4,2),true) ((4,3),true) (good_php_transport p5_34201 p4_1320 RUPResearch.KernelBase.u551912243818 a45793542658 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inr (branch_weaken a45785154050 a45785154050 ((3,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45785154050 a45785154050 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45785154050 a45785154050 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45785154050 a45785154050 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45785154050 a45785154050 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45785154050 a45785154050 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a45785154050 a458110435970 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a458110435970) ((4,3),true) ((4,3),true) (good_php_transport p5_43012 p4_1203 RUPResearch.KernelBase.u689889647210 a458110435970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a45785154050 a664262550050 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a664262550050) ((4,2),true) ((4,2),true) (good_php_transport p5_43012 p4_1302 RUPResearch.KernelBase.u689889647210 a664262550050 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a687741739040 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false),((4,3),false)}

def a687741739042 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false),((4,3),false)}

def a687741739048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false),((4,3),false)}

def a687741739168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false),((4,3),false)}

def a687741739552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false),((4,3),false)}

def a687741741088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false),((4,3),false)}

def a687741771808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,2),false),((4,3),false)}

def a687775293472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,2),false),((4,2),false),((4,3),false)}

def a687875956768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,1),false),((3,2),false),((4,2),false),((4,3),false)}

def a688815513760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((3,3),true),((4,2),false),((4,3),false)}

def a705055828008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,1),false),((3,2),false),((4,1),true),((4,2),false),((4,3),false)}

theorem r86 : RobS (insert first (PHP 5 4)) 1 (↑a687741739040 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a687741739040 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a687741739040 a687741739042 (by decide +kernel) (good_php_insert_witness (C := first) (U := a687741739042) ((3,3),true) ((4,1),true) (good_php_transport p5_20413 p4_0312 RUPResearch.KernelBase.u551912243818 a687741739042 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a687741739040 a687741739042 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687741739042) ((3,3),true) ((4,1),true) (good_php_transport p5_20413 p4_0312 RUPResearch.KernelBase.u551912243818 a687741739042 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687741739040 a687741739048 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687741739048) ((3,3),true) ((4,1),true) (good_php_transport p5_20413 p4_1302 RUPResearch.KernelBase.u551912243818 a687741739048 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687741739040 a687741739040 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687741739040 a687741739168 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687741739168) ((3,3),true) ((4,1),true) (good_php_transport p5_20413 p4_3012 RUPResearch.KernelBase.u551911850602 a687741739168 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687741739040 a687741739552 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687741739552) ((3,3),true) ((4,1),true) (good_php_transport p5_21403 p4_0312 RUPResearch.KernelBase.u551912243818 a687741739552 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687741739040 a687741741088 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687741741088) ((3,3),true) ((4,1),true) (good_php_transport p5_21403 p4_1302 RUPResearch.KernelBase.u551912243818 a687741741088 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687741739040 a687741739040 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687741739040 a687741771808 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687741771808) ((3,3),true) ((4,1),true) (good_php_transport p5_21403 p4_3012 RUPResearch.KernelBase.u551911850602 a687741771808 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687741739040 a687741739040 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687741739040 a687741739040 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a687741739040 a687741739040 ((2,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687741739040 a687741739040 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687741739040 a687775293472 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687775293472) ((3,3),true) ((4,1),true) (good_php_transport p5_23401 p4_0312 RUPResearch.KernelBase.u551912243818 a687775293472 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687741739040 a687875956768 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687875956768) ((3,3),true) ((4,1),true) (good_php_transport p5_23401 p4_1302 RUPResearch.KernelBase.u551912243818 a687875956768 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687741739040 a687741739040 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a687741739040 a688815513760 ((3,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688815513760) ((3,3),true) ((3,3),true) (good_php_transport p5_20143 p4_0132 u621170172010 a688815513760 (by decide +kernel) good621170172010) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687741739040 a713645762600 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713645762600) ((4,1),true) ((4,1),true) (good_php_transport p5_24013 p4_0312 RUPResearch.KernelBase.u689889647210 a713645762600 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inr (branch_weaken a687741739040 a705055828008 ((4,1),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a705055828008) ((4,1),true) ((4,1),true) (good_php_transport p5_20143 p4_1032 u561055433322 a705055828008 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a687741739040 a687741739040 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a687741739040 a687741739040 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a172345663520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,1),false),((4,2),false)}

def a172345663522 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,1),false),((4,2),false)}

def a172345663528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,1),false),((4,2),false)}

def a172345663648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,1),false),((4,2),false)}

def a172345664032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,1),false),((4,2),false)}

def a172345665568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,1),false),((4,2),false)}

def a172345696288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,1),false),((4,2),false)}

def a172379217952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,2),false),((4,1),false),((4,2),false)}

def a172479881248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a449371087008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,2),false),((4,3),true)}

theorem r87 : RobS (insert first (PHP 5 4)) 1 (↑a172345663520 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a172345663520 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a172345663520 a172345663522 (by decide +kernel) (good_php_insert_witness (C := first) (U := a172345663522) ((3,3),true) ((4,3),true) (good_php_transport p5_20413 p4_0132 RUPResearch.KernelBase.u551912243818 a172345663522 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a172345663520 a172345663522 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172345663522) ((3,3),true) ((4,3),true) (good_php_transport p5_20413 p4_0132 RUPResearch.KernelBase.u551912243818 a172345663522 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172345663520 a172345663528 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172345663528) ((3,3),true) ((4,3),true) (good_php_transport p5_20413 p4_1032 RUPResearch.KernelBase.u551911850602 a172345663528 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172345663520 a172345663520 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a172345663520 a172345663648 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172345663648) ((3,3),true) ((4,3),true) (good_php_transport p5_24013 p4_1302 RUPResearch.KernelBase.u551912243818 a172345663648 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172345663520 a172345664032 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172345664032) ((3,3),true) ((4,3),true) (good_php_transport p5_21403 p4_0132 RUPResearch.KernelBase.u551912243818 a172345664032 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172345663520 a172345665568 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172345665568) ((3,3),true) ((4,3),true) (good_php_transport p5_21403 p4_1032 RUPResearch.KernelBase.u551911850602 a172345665568 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172345663520 a172345663520 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a172345663520 a172345696288 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172345696288) ((3,3),true) ((4,3),true) (good_php_transport p5_24103 p4_1302 RUPResearch.KernelBase.u551912243818 a172345696288 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172345663520 a172345663520 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a172345663520 a172345663520 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a172345663520 a172345663520 ((2,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a172345663520 a172345663520 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a172345663520 a172379217952 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172379217952) ((3,3),true) ((4,3),true) (good_php_transport p5_23401 p4_0132 RUPResearch.KernelBase.u551912243818 a172379217952 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172345663520 a172479881248 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172479881248) ((3,3),true) ((4,3),true) (good_php_transport p5_23401 p4_1032 RUPResearch.KernelBase.u551911850602 a172479881248 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172345663520 a172345663520 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a172345663520 a449371087008 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a449371087008) ((4,3),true) ((4,3),true) (good_php_transport p5_20143 p4_3012 u561055433322 a449371087008 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172345663520 a457961021600 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457961021600) ((4,3),true) ((4,3),true) (good_php_transport p5_42013 p4_0123 RUPResearch.KernelBase.u689889647210 a457961021600 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a172345663520 a172345663520 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a172345663520 a172345663520 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a172345663520 a449371087008 ((4,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a449371087008) ((4,3),true) ((4,3),true) (good_php_transport p5_20143 p4_3012 u561055433322 a449371087008 (by decide +kernel) good561055433322) (by decide +kernel)))

def a146575859744 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,0),false),((4,2),false)}

def a146575859746 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,0),false),((4,2),false)}

def a146575859752 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,0),false),((4,2),false)}

def a146575859872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,0),false),((4,2),false)}

def a146575860256 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,0),false),((4,2),false)}

def a146575861792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,0),false),((4,2),false)}

def a146575892512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((4,0),false),((4,2),false)}

def a146609414176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a146710077472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,1),false),((3,2),false),((4,0),false),((4,2),false)}

def a148723343392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

theorem r88 : RobS (insert first (PHP 5 4)) 1 (↑a146575859744 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a146575859744 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a146575859744 a146575859746 (by decide +kernel) (good_php_insert_witness (C := first) (U := a146575859746) ((3,3),true) ((4,1),true) (good_php_transport p5_20413 p4_0132 RUPResearch.KernelBase.u551911850602 a146575859746 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a146575859744 a146575859746 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146575859746) ((3,3),true) ((4,1),true) (good_php_transport p5_20413 p4_0132 RUPResearch.KernelBase.u551911850602 a146575859746 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146575859744 a146575859752 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146575859752) ((3,3),true) ((4,1),true) (good_php_transport p5_24013 p4_0132 RUPResearch.KernelBase.u551912243818 a146575859752 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146575859744 a146575859744 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146575859744 a146575859872 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146575859872) ((3,3),true) ((4,1),true) (good_php_transport p5_24013 p4_0312 RUPResearch.KernelBase.u551912243818 a146575859872 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146575859744 a146575860256 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146575860256) ((3,3),true) ((4,1),true) (good_php_transport p5_21403 p4_0132 RUPResearch.KernelBase.u551911850602 a146575860256 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146575859744 a146575861792 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146575861792) ((3,3),true) ((4,1),true) (good_php_transport p5_24103 p4_0132 RUPResearch.KernelBase.u551912243818 a146575861792 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146575859744 a146575859744 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146575859744 a146575892512 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146575892512) ((3,3),true) ((4,1),true) (good_php_transport p5_24103 p4_0312 RUPResearch.KernelBase.u551912243818 a146575892512 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146575859744 a146575859744 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146575859744 a146575859744 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a146575859744 a146575859744 ((2,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146575859744 a146575859744 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146575859744 a146609414176 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146609414176) ((3,3),true) ((4,1),true) (good_php_transport p5_23401 p4_0132 RUPResearch.KernelBase.u551911850602 a146609414176 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146575859744 a146710077472 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146710077472) ((3,3),true) ((4,1),true) (good_php_transport p5_24301 p4_0132 RUPResearch.KernelBase.u551912243818 a146710077472 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146575859744 a146575859744 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146575859744 a148723343392 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148723343392) ((4,1),true) ((4,3),true) (good_php_transport p5_24301 p4_0312 RUPResearch.KernelBase.u551912243818 a148723343392 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146575859744 a146575859744 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146575859744 a457961021600 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457961021600) ((4,3),true) ((4,3),true) (good_php_transport p5_42013 p4_0123 RUPResearch.KernelBase.u689889647210 a457961021600 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a146575859744 a146575859744 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a146575859744 a713645762600 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a713645762600) ((4,1),true) ((4,1),true) (good_php_transport p5_24013 p4_0312 RUPResearch.KernelBase.u689889647210 a713645762600 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

def a725891547650 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,3),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725891547658 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((2,3),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725891547682 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),false),((2,3),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725891547778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((2,3),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725891549698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),false),((2,3),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725891555842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),false),((2,3),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725891580418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a726026029578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),true),((2,3),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a726965322370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),true),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r89 : RobS (insert first (PHP 5 4)) 1 (↑a725891547650 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a725891547650 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a725891547650 a725891547658 (by decide +kernel) (good_php_insert_witness (C := first) (U := a725891547658) ((3,2),true) ((3,3),true) (good_php_transport p5_40213 p4_1320 RUPResearch.KernelBase.u551912243818 a725891547658 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a725891547650 a725891547650 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725891547650 a725891547658 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725891547658) ((3,2),true) ((3,3),true) (good_php_transport p5_40213 p4_1320 RUPResearch.KernelBase.u551912243818 a725891547658 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725891547650 a725891547682 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725891547682) ((3,2),true) ((3,3),true) (good_php_transport p5_40213 p4_2310 RUPResearch.KernelBase.u551912243818 a725891547682 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725891547650 a725891547778 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725891547778) ((3,2),true) ((3,3),true) (good_php_transport p5_40213 p4_3120 RUPResearch.KernelBase.u551911850602 a725891547778 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725891547650 a725891547650 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725891547650 a725891549698 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725891549698) ((3,2),true) ((3,3),true) (good_php_transport p5_41203 p4_1320 RUPResearch.KernelBase.u551912243818 a725891549698 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725891547650 a725891555842 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725891555842) ((3,2),true) ((3,3),true) (good_php_transport p5_41203 p4_2310 RUPResearch.KernelBase.u551912243818 a725891555842 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725891547650 a725891580418 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725891580418) ((3,2),true) ((3,3),true) (good_php_transport p5_41203 p4_3120 RUPResearch.KernelBase.u551911850602 a725891580418 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725891547650 a725891547650 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a725891547650 a726026029578 ((2,1),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726026029578) ((3,2),true) ((3,3),true) (good_php_transport p5_40123 p4_1230 u561055433322 a726026029578 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725891547650 a726028126730 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726028126730) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_2301 RUPResearch.KernelBase.u689889647210 a726028126730 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725891547650 a725891547650 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725891547650 a725891547650 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725891547650 a726025765378 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726025765378) ((3,2),true) ((3,3),true) (good_php_transport p5_43201 p4_1320 RUPResearch.KernelBase.u551912243818 a726025765378 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725891547650 a727502193282 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a727502193282) ((3,3),true) ((3,3),true) (good_php_transport p5_40132 p4_3120 u561055433322 a727502193282 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inr (branch_weaken a725891547650 a726965322370 ((3,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726965322370) ((3,3),true) ((3,3),true) (good_php_transport p5_40123 p4_1230 u621170172010 a726965322370 (by decide +kernel) good621170172010) (by decide +kernel)))
  · exact Or.inr (branch_weaken a725891547650 a725891547650 ((4,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725891547650 a725891547650 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725891547650 a725891547650 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725891547650 a725891547650 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a37153671176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,1),false),((2,3),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a37153671178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,1),false),((2,3),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a37153671208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,1),false),((2,3),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a37153671304 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,1),false),((2,3),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a37153671688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),false),((2,1),false),((2,3),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a37153679368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,1),false),((2,3),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a37153703944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,1),false),((2,3),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false)}

def a45743671818 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,3),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a312031611016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((1,3),false),((2,1),false),((2,3),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,3),true)}

theorem r90 : RobS (insert first (PHP 5 4)) 1 (↑a37153671176 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a37153671176 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a37153671176 a37153671178 (by decide +kernel) (good_php_insert_witness (C := first) (U := a37153671178) ((4,2),true) ((4,3),true) (good_php_transport p5_30214 p4_0321 RUPResearch.KernelBase.u551912243818 a37153671178 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a37153671176 a37153671178 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37153671178) ((4,2),true) ((4,3),true) (good_php_transport p5_30214 p4_0321 RUPResearch.KernelBase.u551912243818 a37153671178 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37153671176 a37153671176 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37153671176 a37153671208 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37153671208) ((4,2),true) ((4,3),true) (good_php_transport p5_30214 p4_2301 RUPResearch.KernelBase.u551912243818 a37153671208 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37153671176 a37153671304 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37153671304) ((4,2),true) ((4,3),true) (good_php_transport p5_30214 p4_3021 RUPResearch.KernelBase.u551911850602 a37153671304 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37153671176 a37153671688 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37153671688) ((4,2),true) ((4,3),true) (good_php_transport p5_31204 p4_0321 RUPResearch.KernelBase.u551912243818 a37153671688 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37153671176 a37153671176 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37153671176 a37153679368 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37153679368) ((4,2),true) ((4,3),true) (good_php_transport p5_31204 p4_2301 RUPResearch.KernelBase.u551912243818 a37153679368 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37153671176 a37153703944 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37153703944) ((4,2),true) ((4,3),true) (good_php_transport p5_31204 p4_3021 RUPResearch.KernelBase.u551911850602 a37153703944 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inr (branch_weaken a37153671176 a45743671818 ((2,0),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45743671818) ((4,2),true) ((4,3),true) (good_php_transport p5_30124 p4_0231 u561055433322 a45743671818 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37153671176 a37153671176 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37153671176 a45745768970 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45745768970) ((4,2),true) ((4,3),true) (good_php_transport p5_32014 p4_2301 RUPResearch.KernelBase.u689889647210 a45745768970 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37153671176 a37153671176 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37153671176 a37153671176 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a37153671176 a37153671176 ((3,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37153671176 a37153671176 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37153671176 a37153671176 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37153671176 a45743605768 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45743605768) ((4,2),true) ((4,3),true) (good_php_transport p5_34201 p4_0321 RUPResearch.KernelBase.u551912243818 a45743605768 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a37153671176 a37153671176 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a37153671176 a449470564488 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a449470564488) ((4,3),true) ((4,3),true) (good_php_transport p5_30142 p4_3021 u561055433322 a449470564488 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inr (branch_weaken a37153671176 a312031611016 ((4,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a312031611016) ((4,3),true) ((4,3),true) (good_php_transport p5_30124 p4_0231 u621170172010 a312031611016 (by decide +kernel) good621170172010) (by decide +kernel)))

def a11433804290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11433804298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11433804322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11433804418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11433806338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11433812482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a11433837058 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false)}

theorem r91 : RobS (insert first (PHP 5 4)) 1 (↑a11433804290 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a11433804290 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a11433804290 a11433804298 (by decide +kernel) (good_php_insert_witness (C := first) (U := a11433804298) ((4,1),true) ((4,2),true) (good_php_transport p5_30214 p4_1320 RUPResearch.KernelBase.u551912243818 a11433804298 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a11433804290 a11433804290 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11433804290 a11433804298 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11433804298) ((4,1),true) ((4,2),true) (good_php_transport p5_30214 p4_1320 RUPResearch.KernelBase.u551912243818 a11433804298 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11433804290 a11433804322 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11433804322) ((4,1),true) ((4,2),true) (good_php_transport p5_30214 p4_2310 RUPResearch.KernelBase.u551912243818 a11433804322 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11433804290 a11433804418 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11433804418) ((4,1),true) ((4,2),true) (good_php_transport p5_30214 p4_3120 RUPResearch.KernelBase.u551911850602 a11433804418 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11433804290 a11433804290 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11433804290 a11433806338 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11433806338) ((4,1),true) ((4,2),true) (good_php_transport p5_31204 p4_1320 RUPResearch.KernelBase.u551912243818 a11433806338 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11433804290 a11433812482 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11433812482) ((4,1),true) ((4,2),true) (good_php_transport p5_31204 p4_2310 RUPResearch.KernelBase.u551912243818 a11433812482 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11433804290 a11433837058 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11433837058) ((4,1),true) ((4,2),true) (good_php_transport p5_31204 p4_3120 RUPResearch.KernelBase.u551911850602 a11433837058 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11433804290 a11433804290 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11433804290 a148874338850 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148874338850) ((4,1),true) ((4,3),true) (good_php_transport p5_23014 p4_1302 RUPResearch.KernelBase.u689889647210 a148874338850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11433804290 a45795904010 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45795904010) ((4,2),true) ((4,3),true) (good_php_transport p5_23014 p4_2301 RUPResearch.KernelBase.u689889647210 a45795904010 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11433804290 a11433804290 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a11433804290 a11433804290 ((3,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11433804290 a11433804290 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11433804290 a11433804290 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11433804290 a11433804290 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11433804290 a11433804290 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a11433804290 a45793542658 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45793542658) ((4,2),true) ((4,3),true) (good_php_transport p5_34201 p4_1320 RUPResearch.KernelBase.u551912243818 a45793542658 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11433804290 a148872757762 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148872757762) ((4,1),true) ((4,3),true) (good_php_transport p5_34201 p4_2310 RUPResearch.KernelBase.u551912243818 a148872757762 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a11433804290 a561189618178 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a561189618178) ((4,1),true) ((4,2),true) (good_php_transport p5_32401 p4_3120 RUPResearch.KernelBase.u551911850602 a561189618178 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))

def a140133408800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((3,3),false),((4,2),false)}

def a140133408802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((3,3),false),((4,2),false)}

def a140133408808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((3,3),false),((4,2),false)}

def a140133408928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((3,3),false),((4,2),false)}

def a140133409312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((3,3),false),((4,2),false)}

def a140133410848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((3,3),false),((4,2),false)}

def a140133441568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((3,3),false),((4,2),false)}

def a148740121122 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),true),((3,2),false),((3,3),false),((4,0),false),((4,2),false)}

def a415011348640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,2),false),((3,3),false),((4,2),false),((4,3),true)}

theorem r92 : RobS (insert first (PHP 5 4)) 1 (↑a140133408800 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a140133408800 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a140133408800 a140133408802 (by decide +kernel) (good_php_insert_witness (C := first) (U := a140133408802) ((4,1),true) ((4,3),true) (good_php_transport p5_20314 p4_0312 RUPResearch.KernelBase.u551912243818 a140133408802 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a140133408800 a140133408802 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140133408802) ((4,1),true) ((4,3),true) (good_php_transport p5_20314 p4_0312 RUPResearch.KernelBase.u551912243818 a140133408802 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140133408800 a140133408808 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140133408808) ((4,1),true) ((4,3),true) (good_php_transport p5_20314 p4_1302 RUPResearch.KernelBase.u551912243818 a140133408808 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140133408800 a140133408800 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140133408800 a140133408928 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140133408928) ((4,1),true) ((4,3),true) (good_php_transport p5_20314 p4_3012 RUPResearch.KernelBase.u551911850602 a140133408928 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140133408800 a140133409312 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140133409312) ((4,1),true) ((4,3),true) (good_php_transport p5_21304 p4_0312 RUPResearch.KernelBase.u551912243818 a140133409312 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140133408800 a140133410848 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140133410848) ((4,1),true) ((4,3),true) (good_php_transport p5_21304 p4_1302 RUPResearch.KernelBase.u551912243818 a140133410848 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140133408800 a140133408800 ((1,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140133408800 a140133441568 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140133441568) ((4,1),true) ((4,3),true) (good_php_transport p5_21304 p4_3012 RUPResearch.KernelBase.u551911850602 a140133441568 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140133408800 a140133408800 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140133408800 a140133408800 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a140133408800 a140133408800 ((2,2),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140133408800 a140133408800 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a140133408800 a148740121122 ((3,0),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148740121122) ((4,1),true) ((4,3),true) (good_php_transport p5_20134 p4_0132 u561055433322 a148740121122 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140133408800 a148874338850 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148874338850) ((4,1),true) ((4,3),true) (good_php_transport p5_23014 p4_1302 RUPResearch.KernelBase.u689889647210 a148874338850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140133408800 a140133408800 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140133408800 a140133408800 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a140133408800 a148723343392 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a148723343392) ((4,1),true) ((4,3),true) (good_php_transport p5_24301 p4_0312 RUPResearch.KernelBase.u551912243818 a148723343392 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140133408800 a449371087008 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a449371087008) ((4,3),true) ((4,3),true) (good_php_transport p5_20143 p4_3012 u561055433322 a449371087008 (by decide +kernel) good561055433322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a140133408800 a140133408800 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a140133408800 a415011348640 ((4,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a415011348640) ((4,3),true) ((4,3),true) (good_php_transport p5_20134 p4_0132 u621170172010 a415011348640 (by decide +kernel) good621170172010) (by decide +kernel)))

def a725885256194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((2,0),false),((2,2),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725885256202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((2,2),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725885256226 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),false),((2,2),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725885256322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((2,2),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725885258242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725885264386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

def a725885288962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((1,3),false),((2,0),false),((2,2),false),((3,0),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem r93 : RobS (insert first (PHP 5 4)) 1 (↑a725885256194 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a725885256194 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a725885256194 a725885256202 (by decide +kernel) (good_php_insert_witness (C := first) (U := a725885256202) ((2,3),true) ((3,2),true) (good_php_transport p5_40213 p4_1230 RUPResearch.KernelBase.u551912243818 a725885256202 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a725885256194 a725885256194 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725885256194 a725885256202 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725885256202) ((2,3),true) ((3,2),true) (good_php_transport p5_40213 p4_1230 RUPResearch.KernelBase.u551912243818 a725885256202 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725885256194 a725885256226 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725885256226) ((2,3),true) ((3,2),true) (good_php_transport p5_40213 p4_2130 RUPResearch.KernelBase.u551911850602 a725885256226 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725885256194 a725885256322 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725885256322) ((2,3),true) ((3,2),true) (good_php_transport p5_42013 p4_2310 RUPResearch.KernelBase.u551912243818 a725885256322 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725885256194 a725885256194 ((1,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725885256194 a725885258242 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725885258242) ((2,3),true) ((3,2),true) (good_php_transport p5_41203 p4_1230 RUPResearch.KernelBase.u551912243818 a725885258242 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725885256194 a725885264386 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725885264386) ((2,3),true) ((3,2),true) (good_php_transport p5_41203 p4_2130 RUPResearch.KernelBase.u551911850602 a725885264386 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725885256194 a725885288962 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a725885288962) ((2,3),true) ((3,2),true) (good_php_transport p5_42103 p4_2310 RUPResearch.KernelBase.u551912243818 a725885288962 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725885256194 a725885256194 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725885256194 a728037491330 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728037491330) ((2,3),true) ((2,3),true) (good_php_transport p5_24013 p4_1203 RUPResearch.KernelBase.u689889647210 a728037491330 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725885256194 a725885256194 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725885256194 a726028126730 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726028126730) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_2301 RUPResearch.KernelBase.u689889647210 a726028126730 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725885256194 a725885256194 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725885256194 a726019473922 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726019473922) ((2,3),true) ((3,2),true) (good_php_transport p5_43201 p4_1230 RUPResearch.KernelBase.u551912243818 a726019473922 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725885256194 a726422127106 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726422127106) ((2,3),true) ((3,3),true) (good_php_transport p5_42301 p4_2130 RUPResearch.KernelBase.u551911850602 a726422127106 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a725885256194 a728032739842 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a728032739842) ((2,3),true) ((3,2),true) (good_php_transport p5_42301 p4_2310 RUPResearch.KernelBase.u551912243818 a728032739842 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inr (branch_weaken a725885256194 a725885256194 ((4,0),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725885256194 a725885256194 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725885256194 a725885256194 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a725885256194 a725885256194 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a584260651016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false),((4,3),false)}

def a584260651018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false),((4,3),false)}

def a584260651048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false),((4,3),false)}

def a584260651144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false),((4,3),false)}

def a584260651528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false),((4,3),false)}

def a584260659208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false),((4,3),false)}

def a584260683784 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false),((4,3),false)}

def a584294205448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,1),false),((4,3),false)}

def a584797521928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,2),false),((4,1),false),((4,3),false)}

def a586408134664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r94 : RobS (insert first (PHP 5 4)) 1 (↑a584260651016 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a584260651016 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a584260651016 a584260651018 (by decide +kernel) (good_php_insert_witness (C := first) (U := a584260651018) ((3,2),true) ((3,3),true) (good_php_transport p5_20413 p4_0321 RUPResearch.KernelBase.u551912243818 a584260651018 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a584260651016 a584260651018 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584260651018) ((3,2),true) ((3,3),true) (good_php_transport p5_20413 p4_0321 RUPResearch.KernelBase.u551912243818 a584260651018 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584260651016 a584260651016 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584260651016 a584260651048 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584260651048) ((3,2),true) ((3,3),true) (good_php_transport p5_20413 p4_2301 RUPResearch.KernelBase.u551912243818 a584260651048 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584260651016 a584260651144 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584260651144) ((3,2),true) ((3,3),true) (good_php_transport p5_20413 p4_3021 RUPResearch.KernelBase.u551911850602 a584260651144 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584260651016 a584260651528 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584260651528) ((3,2),true) ((3,3),true) (good_php_transport p5_21403 p4_0321 RUPResearch.KernelBase.u551912243818 a584260651528 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584260651016 a584260651016 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584260651016 a584260659208 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584260659208) ((3,2),true) ((3,3),true) (good_php_transport p5_21403 p4_2301 RUPResearch.KernelBase.u551912243818 a584260659208 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584260651016 a584260683784 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584260683784) ((3,2),true) ((3,3),true) (good_php_transport p5_21403 p4_3021 RUPResearch.KernelBase.u551911850602 a584260683784 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584260651016 a584260651016 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a584260651016 a584260651016 ((2,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584260651016 a584260651016 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584260651016 a584260651016 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584260651016 a584294205448 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584294205448) ((3,2),true) ((3,3),true) (good_php_transport p5_23401 p4_0321 RUPResearch.KernelBase.u551912243818 a584294205448 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584260651016 a584260651016 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584260651016 a584797521928 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584797521928) ((3,3),true) ((4,2),true) (good_php_transport p5_23401 p4_2301 RUPResearch.KernelBase.u551912243818 a584797521928 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584260651016 a586408134664 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586408134664) ((3,2),true) ((4,2),true) (good_php_transport p5_23401 p4_3021 RUPResearch.KernelBase.u551911850602 a586408134664 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584260651016 a662106941480 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a662106941480) ((4,2),true) ((4,2),true) (good_php_transport p5_42013 p4_0312 RUPResearch.KernelBase.u689889647210 a662106941480 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584260651016 a584260651016 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a584260651016 a726028126730 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726028126730) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_2301 RUPResearch.KernelBase.u689889647210 a726028126730 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a584260651016 a584260651016 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a171943790600 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false),((4,2),false)}

def a171943790602 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false),((4,2),false)}

def a171943790632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false),((4,2),false)}

def a171943790728 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false),((4,2),false)}

def a171943791112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false),((4,2),false)}

def a171943798792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,2),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false),((4,2),false)}

def a171943823368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((1,3),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((4,1),false),((4,2),false)}

def a171977345032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,1),false),((4,2),false)}

def a172480661512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a174091274248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,3),false),((4,1),false),((4,2),false)}

theorem r95 : RobS (insert first (PHP 5 4)) 1 (↑a171943790600 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a171943790600 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a171943790600 a171943790602 (by decide +kernel) (good_php_insert_witness (C := first) (U := a171943790602) ((3,2),true) ((3,3),true) (good_php_transport p5_20413 p4_0231 RUPResearch.KernelBase.u551912243818 a171943790602 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a171943790600 a171943790602 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171943790602) ((3,2),true) ((3,3),true) (good_php_transport p5_20413 p4_0231 RUPResearch.KernelBase.u551912243818 a171943790602 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171943790600 a171943790600 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171943790600 a171943790632 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171943790632) ((3,2),true) ((3,3),true) (good_php_transport p5_20413 p4_2031 RUPResearch.KernelBase.u551911850602 a171943790632 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171943790600 a171943790728 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171943790728) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_2301 RUPResearch.KernelBase.u551912243818 a171943790728 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171943790600 a171943791112 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171943791112) ((3,2),true) ((3,3),true) (good_php_transport p5_21403 p4_0231 RUPResearch.KernelBase.u551912243818 a171943791112 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171943790600 a171943790600 ((1,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171943790600 a171943798792 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171943798792) ((3,2),true) ((3,3),true) (good_php_transport p5_21403 p4_2031 RUPResearch.KernelBase.u551911850602 a171943798792 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171943790600 a171943823368 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171943823368) ((3,2),true) ((3,3),true) (good_php_transport p5_24103 p4_2301 RUPResearch.KernelBase.u551912243818 a171943823368 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171943790600 a171943790600 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a171943790600 a171943790600 ((2,1),true) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171943790600 a171943790600 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171943790600 a171943790600 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171943790600 a171977345032 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171977345032) ((3,2),true) ((3,3),true) (good_php_transport p5_23401 p4_0231 RUPResearch.KernelBase.u551912243818 a171977345032 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171943790600 a171943790600 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171943790600 a172480661512 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172480661512) ((3,3),true) ((4,3),true) (good_php_transport p5_23401 p4_2031 RUPResearch.KernelBase.u551911850602 a172480661512 (by decide +kernel) RUPResearch.KernelBase.good551911850602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171943790600 a174091274248 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174091274248) ((3,2),true) ((4,3),true) (good_php_transport p5_24301 p4_2301 RUPResearch.KernelBase.u551912243818 a174091274248 (by decide +kernel) RUPResearch.KernelBase.good551912243818) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171943790600 a457559148680 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a457559148680) ((4,3),true) ((4,3),true) (good_php_transport p5_42013 p4_0213 RUPResearch.KernelBase.u689889647210 a457559148680 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a171943790600 a171943790600 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171943790600 a171943790600 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a171943790600 a726028126730 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a726028126730) ((3,2),true) ((3,3),true) (good_php_transport p5_24013 p4_2301 RUPResearch.KernelBase.u689889647210 a726028126730 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))

#print axioms r95

end RUPResearch.KernelDominance6
