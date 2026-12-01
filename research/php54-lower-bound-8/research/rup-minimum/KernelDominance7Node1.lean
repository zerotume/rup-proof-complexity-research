import KernelDominance7Node0

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a2684354720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,2),false),((3,3),false)}

def a2684355232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,0),false),((3,2),false),((3,3),false)}

def a2684356768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,1),false),((3,2),false),((3,3),false)}

def a2684362912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((3,2),false),((3,3),false)}

def a2684387488 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((3,2),false),((3,3),false)}

def a2684485792 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false),((3,2),false),((3,3),false)}

def a2684879008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((3,2),false),((3,3),false)}

def a2686451872 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((3,2),false),((3,3),false)}

def a11274289312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,2),false),((3,3),false),((4,0),false)}

def a37044093088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a37052481696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

def a45735348905 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a45785680550 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

def a140123308192 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,2),false),((3,3),false),((4,2),false)}

def a552440168608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,2),false),((3,3),false),((4,3),false)}

theorem r16 : RobS (insert first (PHP 5 4)) 1 (↑a2684354720 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2684354720 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2684354720 a45785680550 (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785680550) ((4,1),false) ((4,1),false) (good_php_transport p5_03124 p4_2301 RUPResearch.KernelBase.u689889647210 a45785680550 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2684354720 a45785680550 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785680550) ((4,1),false) ((4,1),false) (good_php_transport p5_03124 p4_2301 RUPResearch.KernelBase.u689889647210 a45785680550 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a45735348905 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45735348905) ((4,1),false) ((4,1),false) (good_php_transport p5_30124 p4_2301 RUPResearch.KernelBase.u689889647210 a45735348905 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a2684354720 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2684354720 a2684354720 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2684354720 a2684355232 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2684355232) ((2,3),true) ((4,1),false) (good_php_transport p5_03124 p4_2301 RUPResearch.KernelBase.u2099722 a2684355232 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a2684356768 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2684356768) ((2,3),true) ((4,1),false) (good_php_transport p5_03124 p4_2310 RUPResearch.KernelBase.u2099722 a2684356768 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a2684362912 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2684362912) ((2,3),true) ((4,1),false) (good_php_transport p5_03124 p4_2301 RUPResearch.KernelBase.u133642 a2684362912 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a2684387488 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2684387488) ((2,3),true) ((4,1),false) (good_php_transport p5_03124 p4_3201 RUPResearch.KernelBase.u133642 a2684387488 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a2684485792 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2684485792) ((2,3),true) ((4,1),false) (good_php_transport p5_03214 p4_2301 RUPResearch.KernelBase.u2099722 a2684485792 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a2684879008 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2684879008) ((2,3),true) ((4,1),false) (good_php_transport p5_03214 p4_2310 RUPResearch.KernelBase.u2099722 a2684879008 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a2686451872 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2686451872) ((2,3),true) ((4,1),false) (good_php_transport p5_03214 p4_2301 RUPResearch.KernelBase.u133642 a2686451872 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a37052481696 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37052481696) ((4,1),false) ((4,1),false) (good_php_transport p5_21034 p4_0132 u37054578720 a37052481696 (by decide +kernel) good37054578720) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a45735348905 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45735348905) ((4,1),false) ((4,1),false) (good_php_transport p5_30124 p4_2301 RUPResearch.KernelBase.u689889647210 a45735348905 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a45785680550 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a45785680550) ((4,1),false) ((4,1),false) (good_php_transport p5_03124 p4_2301 RUPResearch.KernelBase.u689889647210 a45785680550 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a2684354720 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2684354720 a2684354720 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2684354720 a11274289312 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11274289312) ((2,3),true) ((4,1),false) (good_php_transport p5_03412 p4_2301 RUPResearch.KernelBase.u2099722 a11274289312 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a37044093088 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a37044093088) ((4,1),false) ((4,1),false) (good_php_transport p5_03412 p4_2310 RUPResearch.KernelBase.u2099722 a37044093088 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a140123308192 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a140123308192) ((2,3),true) ((4,1),false) (good_php_transport p5_03412 p4_2301 RUPResearch.KernelBase.u133642 a140123308192 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2684354720 a552440168608 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a552440168608) ((2,3),true) ((4,1),false) (good_php_transport p5_03412 p4_3201 RUPResearch.KernelBase.u133642 a552440168608 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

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

theorem r17 : RobS (insert first (PHP 5 4)) 1 (↑a2181038210 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2181038210 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2181038210 a174586341530 (by decide +kernel) (good_php_insert_witness (C := first) (U := a174586341530) ((4,1),false) ((4,1),false) (good_php_transport p5_03124 p4_0312 RUPResearch.KernelBase.u689889647210 a174586341530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2181038210 a2181038210 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038210 a174586341530 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174586341530) ((4,1),false) ((4,1),false) (good_php_transport p5_03124 p4_0312 RUPResearch.KernelBase.u689889647210 a174586341530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a174385014950 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174385014950) ((3,2),true) ((3,2),true) (good_php_transport p5_30124 p4_0312 RUPResearch.KernelBase.u689889647210 a174385014950 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2181038210 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038210 a2181038722 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2181038722) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_0312 RUPResearch.KernelBase.u133642 a2181038722 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2181040258 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2181040258) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_0312 RUPResearch.KernelBase.u2099722 a2181040258 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2181046402 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2181046402) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_0321 RUPResearch.KernelBase.u2099722 a2181046402 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2181070978 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2181070978) ((2,3),true) ((3,2),true) (good_php_transport p5_03124 p4_3012 RUPResearch.KernelBase.u133642 a2181070978 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2181169282 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2181169282) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_0312 RUPResearch.KernelBase.u133642 a2181169282 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2181562498 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2181562498) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_0312 RUPResearch.KernelBase.u2099722 a2181562498 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2183135362 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2183135362) ((2,3),true) ((3,2),true) (good_php_transport p5_03214 p4_0321 RUPResearch.KernelBase.u2099722 a2183135362 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2189426818 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2189426818) ((3,2),true) ((4,1),false) (good_php_transport p5_03214 p4_3012 RUPResearch.KernelBase.u133642 a2189426818 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2181038210 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038210 a174385014950 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174385014950) ((3,2),true) ((3,2),true) (good_php_transport p5_30124 p4_0312 RUPResearch.KernelBase.u689889647210 a174385014950 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a174586341530 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a174586341530) ((4,1),false) ((4,1),false) (good_php_transport p5_03124 p4_0312 RUPResearch.KernelBase.u689889647210 a174586341530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a2181038210 ((3,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2181038210 a10770972802 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10770972802) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_0312 RUPResearch.KernelBase.u133642 a10770972802 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2181038210 a36540776578 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36540776578) ((4,1),false) ((4,1),false) (good_php_transport p5_03412 p4_0312 RUPResearch.KernelBase.u2099722 a36540776578 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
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

theorem r18 : RobS (insert first (PHP 5 4)) 1 (↑a671088680 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a671088680 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a671088680 a560132686505 (by decide +kernel) (good_php_insert_witness (C := first) (U := a560132686505) ((3,3),true) ((3,3),true) (good_php_transport p5_30124 p4_1203 RUPResearch.KernelBase.u689889647210 a560132686505 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inr (branch_weaken a671088680 a560132686505 ((0,0),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560132686505) ((3,3),true) ((3,3),true) (good_php_transport p5_30124 p4_1203 RUPResearch.KernelBase.u689889647210 a560132686505 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a671088680 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088680 a671088680 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088680 a560132686505 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560132686505) ((3,3),true) ((3,3),true) (good_php_transport p5_30124 p4_1203 RUPResearch.KernelBase.u689889647210 a560132686505 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a671089192 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a671089192) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_1203 RUPResearch.KernelBase.u2099722 a671089192 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a671090728 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a671090728) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_1203 RUPResearch.KernelBase.u133642 a671090728 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a671096872 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a671096872) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_2103 RUPResearch.KernelBase.u133642 a671096872 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a671121448 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a671121448) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_1230 RUPResearch.KernelBase.u2099722 a671121448 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a671219752 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a671219752) ((2,3),true) ((3,3),true) (good_php_transport p5_03214 p4_1203 RUPResearch.KernelBase.u2099722 a671219752 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a671612968 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a671612968) ((2,3),true) ((3,3),true) (good_php_transport p5_03214 p4_1203 RUPResearch.KernelBase.u133642 a671612968 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a673185832 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a673185832) ((2,3),true) ((3,3),true) (good_php_transport p5_03214 p4_2103 RUPResearch.KernelBase.u133642 a673185832 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a679477288 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a679477288) ((3,3),true) ((4,1),false) (good_php_transport p5_03214 p4_1230 RUPResearch.KernelBase.u2099722 a679477288 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a560132686505 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560132686505) ((3,3),true) ((3,3),true) (good_php_transport p5_30124 p4_1203 RUPResearch.KernelBase.u689889647210 a560132686505 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a671088680 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a671088680 a671088680 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a671088680 a560132686505 ((3,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560132686505) ((3,3),true) ((3,3),true) (good_php_transport p5_30124 p4_1203 RUPResearch.KernelBase.u689889647210 a560132686505 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a9261023272 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9261023272) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_1203 RUPResearch.KernelBase.u2099722 a9261023272 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a35030827048 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35030827048) ((4,1),false) ((4,1),false) (good_php_transport p5_03412 p4_1203 RUPResearch.KernelBase.u133642 a35030827048 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a138110042152 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138110042152) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_2103 RUPResearch.KernelBase.u133642 a138110042152 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a671088680 a550426902568 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550426902568) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_1230 RUPResearch.KernelBase.u2099722 a550426902568 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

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

theorem r19 : RobS (insert first (PHP 5 4)) 1 (↑a167772170 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a167772170 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a167772170 a689788985450 (by decide +kernel) (good_php_insert_witness (C := first) (U := a689788985450) ((3,2),true) ((3,2),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u689889647210 a689788985450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a167772170 a167772170 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772170 a167772170 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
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
  · exact Or.inl (branch_weaken a167772170 a167772170 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772170 a167772170 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772170 a688983679130 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688983679130) ((3,3),true) ((3,3),true) (good_php_transport p5_30124 p4_0123 RUPResearch.KernelBase.u689889647210 a688983679130 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a689788985450 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689788985450) ((3,2),true) ((3,2),true) (good_php_transport p5_03124 p4_0123 RUPResearch.KernelBase.u689889647210 a689788985450 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a8757706762 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8757706762) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u133642 a8757706762 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a34527510538 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34527510538) ((4,1),false) ((4,1),false) (good_php_transport p5_03412 p4_1023 RUPResearch.KernelBase.u133642 a34527510538 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a137606725642 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137606725642) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_0123 RUPResearch.KernelBase.u2099722 a137606725642 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a167772170 a549923586058 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549923586058) ((2,3),true) ((3,2),true) (good_php_transport p5_03412 p4_0132 RUPResearch.KernelBase.u2099722 a549923586058 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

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

def a586909517930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,1),false),((2,3),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r20 : RobS (insert first (PHP 5 4)) 1 (↑a570425378 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a570425378 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a570425378 a586909517930 (by decide +kernel) (good_php_insert_witness (C := first) (U := a586909517930) ((4,1),false) ((4,1),false) (good_php_transport p5_03124 p4_0213 RUPResearch.KernelBase.u689889647210 a586909517930 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a570425378 a570425378 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a570425378 a586909517930 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586909517930) ((4,1),false) ((4,1),false) (good_php_transport p5_03124 p4_0213 RUPResearch.KernelBase.u689889647210 a586909517930 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a570425378 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a570425378 a585902885030 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a585902885030) ((3,3),true) ((3,3),true) (good_php_transport p5_30124 p4_0213 RUPResearch.KernelBase.u689889647210 a585902885030 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a570425890 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a570425890) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_0213 RUPResearch.KernelBase.u133642 a570425890 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a570427426 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a570427426) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_0213 RUPResearch.KernelBase.u2099722 a570427426 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a570433570 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a570433570) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_2013 RUPResearch.KernelBase.u133642 a570433570 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a570458146 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a570458146) ((2,3),true) ((3,3),true) (good_php_transport p5_03124 p4_0231 RUPResearch.KernelBase.u2099722 a570458146 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a570556450 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a570556450) ((2,3),true) ((3,3),true) (good_php_transport p5_03214 p4_0213 RUPResearch.KernelBase.u133642 a570556450 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a570949666 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a570949666) ((2,3),true) ((3,3),true) (good_php_transport p5_03214 p4_0213 RUPResearch.KernelBase.u2099722 a570949666 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a572522530 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a572522530) ((2,3),true) ((3,3),true) (good_php_transport p5_03214 p4_2013 RUPResearch.KernelBase.u133642 a572522530 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a578813986 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a578813986) ((3,3),true) ((4,1),false) (good_php_transport p5_03214 p4_0231 RUPResearch.KernelBase.u2099722 a578813986 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a570425378 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a570425378 a585902885030 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a585902885030) ((3,3),true) ((3,3),true) (good_php_transport p5_30124 p4_0213 RUPResearch.KernelBase.u689889647210 a585902885030 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a570425378 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a570425378 a586909517930 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586909517930) ((4,1),false) ((4,1),false) (good_php_transport p5_03124 p4_0213 RUPResearch.KernelBase.u689889647210 a586909517930 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a9160359970 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9160359970) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_0213 RUPResearch.KernelBase.u133642 a9160359970 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a34930163746 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34930163746) ((4,1),false) ((4,1),false) (good_php_transport p5_03412 p4_0213 RUPResearch.KernelBase.u2099722 a34930163746 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a138009378850 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138009378850) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_2013 RUPResearch.KernelBase.u133642 a138009378850 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a570425378 a550326239266 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550326239266) ((2,3),true) ((3,3),true) (good_php_transport p5_03412 p4_0231 RUPResearch.KernelBase.u2099722 a550326239266 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

def a8913032 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,3),false)}

def a8913544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((2,1),false),((2,3),false)}

def a8915080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((2,1),false),((2,3),false)}

def a8921224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((2,1),false),((2,3),false)}

def a8945800 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((2,1),false),((2,3),false)}

def a42467464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,3),false),((3,0),false)}

def a143130760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,3),false),((3,1),false)}

def a545783944 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,3),false),((3,2),false)}

def a2156396680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,3),false),((3,3),false)}

def a8598847624 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,3),false),((4,0),false)}

def a34368651400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,3),false),((4,1),false)}

def a137447866504 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,3),false),((4,2),false)}

def a146609414825 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a146610397850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,0),false),((1,2),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

def a549764726920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((2,3),false),((4,3),false)}

theorem r21 : RobS (insert first (PHP 5 4)) 1 (↑a8913032 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8913032 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8913032 a146610397850 (by decide +kernel) (good_php_insert_witness (C := first) (U := a146610397850) ((3,3),true) ((4,1),false) (good_php_transport p5_02134 p4_1302 RUPResearch.KernelBase.u689889647210 a146610397850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8913032 a146610397850 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146610397850) ((3,3),true) ((4,1),false) (good_php_transport p5_02134 p4_1302 RUPResearch.KernelBase.u689889647210 a146610397850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a8913032 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8913032 a146609414825 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146609414825) ((3,3),true) ((4,1),false) (good_php_transport p5_20134 p4_1302 RUPResearch.KernelBase.u689889647210 a146609414825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a8913032 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8913032 a8913544 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8913544) ((3,2),true) ((3,3),true) (good_php_transport p5_02134 p4_1302 RUPResearch.KernelBase.u2099722 a8913544 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a8915080 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8915080) ((3,2),true) ((3,3),true) (good_php_transport p5_02134 p4_1302 RUPResearch.KernelBase.u133642 a8915080 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a8921224 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8921224) ((3,2),true) ((3,3),true) (good_php_transport p5_02134 p4_1320 RUPResearch.KernelBase.u2099722 a8921224 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a8945800 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8945800) ((3,2),true) ((3,3),true) (good_php_transport p5_02134 p4_3102 RUPResearch.KernelBase.u133642 a8945800 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a146609414825 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146609414825) ((3,3),true) ((4,1),false) (good_php_transport p5_20134 p4_1302 RUPResearch.KernelBase.u689889647210 a146609414825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a8913032 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8913032 a146610397850 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146610397850) ((3,3),true) ((4,1),false) (good_php_transport p5_02134 p4_1302 RUPResearch.KernelBase.u689889647210 a146610397850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a8913032 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8913032 a42467464 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42467464) ((3,2),true) ((3,3),true) (good_php_transport p5_02314 p4_1302 RUPResearch.KernelBase.u2099722 a42467464 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a143130760 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a143130760) ((3,2),true) ((3,3),true) (good_php_transport p5_02314 p4_1302 RUPResearch.KernelBase.u133642 a143130760 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a545783944 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545783944) ((3,3),true) ((4,1),false) (good_php_transport p5_02314 p4_1320 RUPResearch.KernelBase.u2099722 a545783944 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a2156396680 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2156396680) ((3,2),true) ((4,1),false) (good_php_transport p5_02314 p4_3102 RUPResearch.KernelBase.u133642 a2156396680 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a8598847624 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8598847624) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_1302 RUPResearch.KernelBase.u2099722 a8598847624 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a34368651400 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34368651400) ((4,1),false) ((4,1),false) (good_php_transport p5_02413 p4_1302 RUPResearch.KernelBase.u133642 a34368651400 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a137447866504 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447866504) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_1320 RUPResearch.KernelBase.u2099722 a137447866504 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8913032 a549764726920 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549764726920) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_3102 RUPResearch.KernelBase.u133642 a549764726920 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

def a2621480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,2),false)}

def a2621992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((2,1),false),((2,2),false)}

def a2623528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((2,1),false),((2,2),false)}

def a2629672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((2,1),false),((2,2),false)}

def a2654248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((2,1),false),((2,2),false)}

def a36175912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,2),false),((3,0),false)}

def a136839208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,2),false),((3,1),false)}

def a539492392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,2),false),((3,2),false)}

def a2150105128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,2),false),((3,3),false)}

def a8592556072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,2),false),((4,0),false)}

def a34362359848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,2),false),((4,1),false)}

def a137441574952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,2),false),((4,2),false)}

def a549758435368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((2,2),false),((4,3),false)}

def a560533766825 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

def a560537895530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

theorem r22 : RobS (insert first (PHP 5 4)) 1 (↑a2621480 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2621480 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2621480 a560537895530 (by decide +kernel) (good_php_insert_witness (C := first) (U := a560537895530) ((3,2),true) ((4,1),false) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u689889647210 a560537895530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2621480 a560537895530 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560537895530) ((3,2),true) ((4,1),false) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u689889647210 a560537895530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2621480 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621480 a2621480 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621480 a560533766825 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560533766825) ((2,3),true) ((2,3),true) (good_php_transport p5_20134 p4_1203 RUPResearch.KernelBase.u689889647210 a560533766825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2621992 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2621992) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u2099722 a2621992 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2623528 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2623528) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u133642 a2623528 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2629672 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2629672) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_2103 RUPResearch.KernelBase.u133642 a2629672 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2654248 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2654248) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_1230 RUPResearch.KernelBase.u2099722 a2654248 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a560533766825 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560533766825) ((2,3),true) ((2,3),true) (good_php_transport p5_20134 p4_1203 RUPResearch.KernelBase.u689889647210 a560533766825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2621480 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621480 a2621480 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2621480 a560537895530 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a560537895530) ((3,2),true) ((4,1),false) (good_php_transport p5_02134 p4_1203 RUPResearch.KernelBase.u689889647210 a560537895530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a36175912 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a36175912) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_1203 RUPResearch.KernelBase.u2099722 a36175912 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a136839208 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a136839208) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_1203 RUPResearch.KernelBase.u133642 a136839208 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a539492392 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a539492392) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_2103 RUPResearch.KernelBase.u133642 a539492392 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a2150105128 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2150105128) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_1230 RUPResearch.KernelBase.u2099722 a2150105128 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a8592556072 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592556072) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_1203 RUPResearch.KernelBase.u2099722 a8592556072 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a34362359848 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34362359848) ((4,1),false) ((4,1),false) (good_php_transport p5_02413 p4_1203 RUPResearch.KernelBase.u133642 a34362359848 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a137441574952 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137441574952) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_2103 RUPResearch.KernelBase.u133642 a137441574952 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2621480 a549758435368 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549758435368) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_1230 RUPResearch.KernelBase.u2099722 a549758435368 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

def a655370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,1),false)}

def a655882 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((2,0),false),((2,1),false)}

def a657418 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((2,0),false),((2,1),false)}

def a663562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,2),false),((2,0),false),((2,1),false)}

def a688138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,3),false),((2,0),false),((2,1),false)}

def a34209802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,1),false),((3,0),false)}

def a134873098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,1),false),((3,1),false)}

def a537526282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,1),false),((3,2),false)}

def a2148139018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,1),false),((3,3),false)}

def a8590589962 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,1),false),((4,0),false)}

def a34360393738 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,1),false),((4,1),false)}

def a137439608842 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,1),false),((4,2),false)}

def a549756469258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,0),false),((2,1),false),((4,3),false)}

def a689886109850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,2),false),((3,3),false),((4,2),false),((4,3),false)}

theorem r23 : RobS (insert first (PHP 5 4)) 1 (↑a655370 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a655370 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a655370 a689886109850 (by decide +kernel) (good_php_insert_witness (C := first) (U := a689886109850) ((2,3),true) ((2,3),true) (good_php_transport p5_20134 p4_0123 RUPResearch.KernelBase.u689889647210 a689886109850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a655370 a655370 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655370 a655370 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inr (branch_weaken a655370 a689886109850 ((0,2),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689886109850) ((2,3),true) ((2,3),true) (good_php_transport p5_20134 p4_0123 RUPResearch.KernelBase.u689889647210 a689886109850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a689886109850 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689886109850) ((2,3),true) ((2,3),true) (good_php_transport p5_20134 p4_0123 RUPResearch.KernelBase.u689889647210 a689886109850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a655882 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a655882) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u133642 a655882 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a657418 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a657418) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_1023 RUPResearch.KernelBase.u133642 a657418 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a663562 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a663562) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_0123 RUPResearch.KernelBase.u2099722 a663562 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a688138 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a688138) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_0132 RUPResearch.KernelBase.u2099722 a688138 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a655370 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655370 a655370 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a655370 a689886109850 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689886109850) ((2,3),true) ((2,3),true) (good_php_transport p5_20134 p4_0123 RUPResearch.KernelBase.u689889647210 a689886109850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inr (branch_weaken a655370 a689886109850 ((2,3),true) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a689886109850) ((2,3),true) ((2,3),true) (good_php_transport p5_20134 p4_0123 RUPResearch.KernelBase.u689889647210 a689886109850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a34209802 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34209802) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_0123 RUPResearch.KernelBase.u133642 a34209802 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a134873098 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a134873098) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_1023 RUPResearch.KernelBase.u133642 a134873098 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a537526282 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a537526282) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_0123 RUPResearch.KernelBase.u2099722 a537526282 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a2148139018 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2148139018) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_0132 RUPResearch.KernelBase.u2099722 a2148139018 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a8590589962 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8590589962) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_0123 RUPResearch.KernelBase.u133642 a8590589962 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a34360393738 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34360393738) ((4,1),false) ((4,1),false) (good_php_transport p5_02413 p4_1023 RUPResearch.KernelBase.u133642 a34360393738 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a137439608842 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137439608842) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_0123 RUPResearch.KernelBase.u2099722 a137439608842 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a655370 a549756469258 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549756469258) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_0132 RUPResearch.KernelBase.u2099722 a549756469258 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

def a10485920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((2,3),false)}

def a10486432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,0),false),((2,2),false),((2,3),false)}

def a10487968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,1),false),((2,2),false),((2,3),false)}

def a10494112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,2),false),((2,3),false)}

def a10518688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((2,2),false),((2,3),false)}

def a44040352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((2,3),false),((3,0),false)}

def a144703648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((2,3),false),((3,1),false)}

def a547356832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((2,3),false),((3,2),false)}

def a2157969568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((2,3),false),((3,3),false)}

def a8600420512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((2,3),false),((4,0),false)}

def a34370224288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((2,3),false),((4,1),false)}

def a43128326825 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a43128523430 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

def a137449439392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((2,3),false),((4,2),false)}

def a549766299808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((2,3),false),((4,3),false)}

theorem r24 : RobS (insert first (PHP 5 4)) 1 (↑a10485920 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a10485920 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a10485920 a43128523430 (by decide +kernel) (good_php_insert_witness (C := first) (U := a43128523430) ((4,1),false) ((4,1),false) (good_php_transport p5_02134 p4_2301 RUPResearch.KernelBase.u689889647210 a43128523430 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a10485920 a43128523430 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43128523430) ((4,1),false) ((4,1),false) (good_php_transport p5_02134 p4_2301 RUPResearch.KernelBase.u689889647210 a43128523430 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a43128326825 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43128326825) ((4,1),false) ((4,1),false) (good_php_transport p5_20134 p4_2301 RUPResearch.KernelBase.u689889647210 a43128326825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a10485920 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10485920 a10485920 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10485920 a10486432 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10486432) ((3,2),true) ((3,3),true) (good_php_transport p5_02134 p4_2301 RUPResearch.KernelBase.u2099722 a10486432 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a10487968 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10487968) ((3,2),true) ((3,3),true) (good_php_transport p5_02134 p4_2310 RUPResearch.KernelBase.u2099722 a10487968 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a10494112 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10494112) ((3,2),true) ((3,3),true) (good_php_transport p5_02134 p4_2301 RUPResearch.KernelBase.u133642 a10494112 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a10518688 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10518688) ((3,2),true) ((3,3),true) (good_php_transport p5_02134 p4_3201 RUPResearch.KernelBase.u133642 a10518688 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a43128326825 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43128326825) ((4,1),false) ((4,1),false) (good_php_transport p5_20134 p4_2301 RUPResearch.KernelBase.u689889647210 a43128326825 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a43128523430 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43128523430) ((4,1),false) ((4,1),false) (good_php_transport p5_02134 p4_2301 RUPResearch.KernelBase.u689889647210 a43128523430 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a10485920 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10485920 a10485920 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a10485920 a44040352 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a44040352) ((3,2),true) ((3,3),true) (good_php_transport p5_02314 p4_2301 RUPResearch.KernelBase.u2099722 a44040352 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a144703648 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a144703648) ((3,2),true) ((3,3),true) (good_php_transport p5_02314 p4_2310 RUPResearch.KernelBase.u2099722 a144703648 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a547356832 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a547356832) ((3,3),true) ((4,1),false) (good_php_transport p5_02314 p4_2301 RUPResearch.KernelBase.u133642 a547356832 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a2157969568 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2157969568) ((3,2),true) ((4,1),false) (good_php_transport p5_02314 p4_3201 RUPResearch.KernelBase.u133642 a2157969568 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a8600420512 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8600420512) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_2301 RUPResearch.KernelBase.u2099722 a8600420512 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a34370224288 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34370224288) ((4,1),false) ((4,1),false) (good_php_transport p5_02413 p4_2310 RUPResearch.KernelBase.u2099722 a34370224288 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a137449439392 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137449439392) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_2301 RUPResearch.KernelBase.u133642 a137449439392 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a10485920 a549766299808 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549766299808) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_3201 RUPResearch.KernelBase.u133642 a549766299808 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

def a8519810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,3),false)}

def a8520322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((2,0),false),((2,3),false)}

def a8521858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((2,0),false),((2,3),false)}

def a8528002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((2,0),false),((2,3),false)}

def a8552578 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((2,0),false),((2,3),false)}

def a42074242 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,3),false),((3,0),false)}

def a142737538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,3),false),((3,1),false)}

def a545390722 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,3),false),((3,2),false)}

def a2156003458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,3),false),((3,3),false)}

def a8598454402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,3),false),((4,0),false)}

def a34368258178 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,3),false),((4,1),false)}

def a137447473282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,3),false),((4,2),false)}

def a172479883430 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a172480669850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((0,3),false),((1,1),false),((1,2),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,2),false),((4,1),false),((4,2),false)}

def a549764333698 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((2,3),false),((4,3),false)}

theorem r25 : RobS (insert first (PHP 5 4)) 1 (↑a8519810 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8519810 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8519810 a172480669850 (by decide +kernel) (good_php_insert_witness (C := first) (U := a172480669850) ((4,1),false) ((4,1),false) (good_php_transport p5_02134 p4_0312 RUPResearch.KernelBase.u689889647210 a172480669850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8519810 a8519810 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519810 a172480669850 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172480669850) ((4,1),false) ((4,1),false) (good_php_transport p5_02134 p4_0312 RUPResearch.KernelBase.u689889647210 a172480669850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a172479883430 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172479883430) ((4,1),false) ((4,1),false) (good_php_transport p5_20134 p4_0312 RUPResearch.KernelBase.u689889647210 a172479883430 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a8519810 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519810 a8520322 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8520322) ((3,2),true) ((3,3),true) (good_php_transport p5_02134 p4_0312 RUPResearch.KernelBase.u133642 a8520322 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a8521858 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8521858) ((3,2),true) ((3,3),true) (good_php_transport p5_02134 p4_0312 RUPResearch.KernelBase.u2099722 a8521858 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a8528002 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8528002) ((3,2),true) ((3,3),true) (good_php_transport p5_02134 p4_0321 RUPResearch.KernelBase.u2099722 a8528002 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a8552578 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8552578) ((3,2),true) ((3,3),true) (good_php_transport p5_02134 p4_3012 RUPResearch.KernelBase.u133642 a8552578 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a8519810 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519810 a172479883430 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172479883430) ((4,1),false) ((4,1),false) (good_php_transport p5_20134 p4_0312 RUPResearch.KernelBase.u689889647210 a172479883430 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a172480669850 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a172480669850) ((4,1),false) ((4,1),false) (good_php_transport p5_02134 p4_0312 RUPResearch.KernelBase.u689889647210 a172480669850 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a8519810 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8519810 a42074242 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a42074242) ((3,2),true) ((3,3),true) (good_php_transport p5_02314 p4_0312 RUPResearch.KernelBase.u133642 a42074242 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a142737538 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a142737538) ((3,2),true) ((3,3),true) (good_php_transport p5_02314 p4_0312 RUPResearch.KernelBase.u2099722 a142737538 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a545390722 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a545390722) ((3,3),true) ((4,1),false) (good_php_transport p5_02314 p4_0321 RUPResearch.KernelBase.u2099722 a545390722 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a2156003458 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2156003458) ((3,2),true) ((4,1),false) (good_php_transport p5_02314 p4_3012 RUPResearch.KernelBase.u133642 a2156003458 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a8598454402 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8598454402) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_0312 RUPResearch.KernelBase.u133642 a8598454402 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a34368258178 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34368258178) ((4,1),false) ((4,1),false) (good_php_transport p5_02413 p4_0312 RUPResearch.KernelBase.u2099722 a34368258178 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a137447473282 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137447473282) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_0321 RUPResearch.KernelBase.u2099722 a137447473282 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8519810 a549764333698 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549764333698) ((3,2),true) ((3,3),true) (good_php_transport p5_02413 p4_3012 RUPResearch.KernelBase.u133642 a549764333698 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))

def a2228258 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((2,2),false)}

def a2228770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((2,0),false),((2,2),false)}

def a2230306 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((2,0),false),((2,2),false)}

def a2236450 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,0),false),((2,2),false)}

def a2261026 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((2,0),false),((2,2),false)}

def a35782690 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((2,2),false),((3,0),false)}

def a136445986 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((2,2),false),((3,1),false)}

def a539099170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((2,2),false),((3,2),false)}

def a2149711906 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((2,2),false),((3,3),false)}

def a8592162850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((2,2),false),((4,0),false)}

def a34361966626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((2,2),false),((4,1),false)}

def a137441181730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((2,2),false),((4,2),false)}

def a549758042146 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((2,2),false),((4,3),false)}

def a586404235430 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),true),((0,2),false),((0,3),false),((1,1),false),((1,3),false),((2,0),false),((2,1),false),((2,2),false),((2,3),true),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

def a586408167530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,1),false),((1,3),false),((2,0),false),((2,1),true),((2,2),false),((2,3),false),((3,1),false),((3,3),false),((4,1),false),((4,3),false)}

theorem r26 : RobS (insert first (PHP 5 4)) 1 (↑a2228258 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a2228258 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2228258 a586408167530 (by decide +kernel) (good_php_insert_witness (C := first) (U := a586408167530) ((4,1),false) ((4,1),false) (good_php_transport p5_02134 p4_0213 RUPResearch.KernelBase.u689889647210 a586408167530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2228258 a2228258 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2228258 a586408167530 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586408167530) ((4,1),false) ((4,1),false) (good_php_transport p5_02134 p4_0213 RUPResearch.KernelBase.u689889647210 a586408167530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a2228258 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2228258 a586404235430 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586404235430) ((2,3),true) ((2,3),true) (good_php_transport p5_20134 p4_0213 RUPResearch.KernelBase.u689889647210 a586404235430 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a2228770 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2228770) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_0213 RUPResearch.KernelBase.u133642 a2228770 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a2230306 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2230306) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_0213 RUPResearch.KernelBase.u2099722 a2230306 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a2236450 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2236450) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_2013 RUPResearch.KernelBase.u133642 a2236450 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a2261026 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2261026) ((2,3),true) ((3,2),true) (good_php_transport p5_02134 p4_0231 RUPResearch.KernelBase.u2099722 a2261026 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a2228258 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2228258 a586404235430 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586404235430) ((2,3),true) ((2,3),true) (good_php_transport p5_20134 p4_0213 RUPResearch.KernelBase.u689889647210 a586404235430 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a2228258 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2228258 a586408167530 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a586408167530) ((4,1),false) ((4,1),false) (good_php_transport p5_02134 p4_0213 RUPResearch.KernelBase.u689889647210 a586408167530 (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a35782690 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a35782690) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_0213 RUPResearch.KernelBase.u133642 a35782690 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a136445986 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a136445986) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_0213 RUPResearch.KernelBase.u2099722 a136445986 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a539099170 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a539099170) ((2,3),true) ((3,3),true) (good_php_transport p5_02314 p4_2013 RUPResearch.KernelBase.u133642 a539099170 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a2149711906 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a2149711906) ((2,3),true) ((3,2),true) (good_php_transport p5_02314 p4_0231 RUPResearch.KernelBase.u2099722 a2149711906 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a8592162850 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8592162850) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_0213 RUPResearch.KernelBase.u133642 a8592162850 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a34361966626 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a34361966626) ((4,1),false) ((4,1),false) (good_php_transport p5_02413 p4_0213 RUPResearch.KernelBase.u2099722 a34361966626 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a137441181730 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137441181730) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_2013 RUPResearch.KernelBase.u133642 a137441181730 (by decide +kernel) RUPResearch.KernelBase.good133642) (by decide +kernel)))
  · exact Or.inl (branch_weaken a2228258 a549758042146 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549758042146) ((2,3),true) ((3,2),true) (good_php_transport p5_02413 p4_0231 RUPResearch.KernelBase.u2099722 a549758042146 (by decide +kernel) RUPResearch.KernelBase.good2099722) (by decide +kernel)))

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

theorem r27 : RobS (insert first (PHP 5 4)) 1 (↑a8726249600 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a8726249600 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8726249600 a8726249602 (by decide +kernel) (good_php_insert_witness (C := first) (U := a8726249602) ((2,3),true) ((3,2),true) (good_php_transport p5_04321 p4_0312 RUPResearch.KernelBase.u2149581322 a8726249602 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8726249600 a8726249602 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8726249602) ((2,3),true) ((3,2),true) (good_php_transport p5_04321 p4_0312 RUPResearch.KernelBase.u2149581322 a8726249602 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a8726249608 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8726249608) ((2,3),true) ((3,2),true) (good_php_transport p5_03421 p4_1302 RUPResearch.KernelBase.u2149581322 a8726249608 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a8726249632 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8726249632) ((2,3),true) ((3,2),true) (good_php_transport p5_02431 p4_2301 RUPResearch.KernelBase.u2149581322 a8726249632 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a8726249600 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8726249600 a8726250112 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8726250112) ((2,3),true) ((3,2),true) (good_php_transport p5_14320 p4_0123 RUPResearch.KernelBase.u550293209602 a8726250112 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a8726251648 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8726251648) ((2,3),true) ((3,2),true) (good_php_transport p5_13420 p4_1023 RUPResearch.KernelBase.u550293209602 a8726251648 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a8726257792 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8726257792) ((2,3),true) ((3,2),true) (good_php_transport p5_12430 p4_2013 RUPResearch.KernelBase.u550293209602 a8726257792 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a8726282368 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8726282368) ((2,3),true) ((3,2),true) (good_php_transport p5_01432 p4_3012 RUPResearch.KernelBase.u550293209602 a8726282368 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a8726380672 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8726380672) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_0213 RUPResearch.KernelBase.u2149581322 a8726380672 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a8726773888 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8726773888) ((2,3),true) ((3,2),true) (good_php_transport p5_23401 p4_1203 RUPResearch.KernelBase.u2149581322 a8726773888 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a8726249600 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8726249600 a8734638208 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8734638208) ((3,2),true) ((3,3),true) (good_php_transport p5_20431 p4_3201 RUPResearch.KernelBase.u2149581322 a8734638208 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a8759804032 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a8759804032) ((2,3),true) ((3,2),true) (good_php_transport p5_34201 p4_0123 RUPResearch.KernelBase.u2149581322 a8759804032 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a8726249600 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8726249600 a9263120512 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9263120512) ((2,3),true) ((3,3),true) (good_php_transport p5_32401 p4_2103 RUPResearch.KernelBase.u2149581322 a9263120512 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a10873733248 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a10873733248) ((2,3),true) ((3,2),true) (good_php_transport p5_30421 p4_3102 RUPResearch.KernelBase.u2149581322 a10873733248 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a8726249600 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8726249600 a43085987968 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43085987968) ((4,1),false) ((4,1),false) (good_php_transport p5_43201 p4_1023 RUPResearch.KernelBase.u2149581322 a43085987968 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a146165203072 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146165203072) ((2,3),true) ((3,2),true) (good_php_transport p5_42301 p4_2013 RUPResearch.KernelBase.u2149581322 a146165203072 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a8726249600 a558482063488 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558482063488) ((2,3),true) ((3,2),true) (good_php_transport p5_40321 p4_3012 RUPResearch.KernelBase.u2149581322 a558482063488 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a137473032320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473032322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473032328 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473032352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473032832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473034368 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473040512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473065088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((3,0),false),((4,2),false)}

def a137473163392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((3,0),false),((4,2),false)}

def a137475129472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false),((3,0),false),((4,2),false)}

def a137481420928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((3,0),false),((4,2),false)}

def a137607250048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((3,1),false),((4,2),false)}

def a138009903232 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((3,2),false),((4,2),false)}

def a139620515968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((3,3),false),((4,2),false)}

def a146062966912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((4,0),false),((4,2),false)}

def a171832770688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((4,1),false),((4,2),false)}

def a687228846208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((4,2),false),((4,3),false)}

theorem r28 : RobS (insert first (PHP 5 4)) 1 (↑a137473032320 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137473032320 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137473032320 a137473032322 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473032322) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_0312 RUPResearch.KernelBase.u2149581322 a137473032322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137473032320 a137473032322 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473032322) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_0312 RUPResearch.KernelBase.u2149581322 a137473032322 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473032328 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473032328) ((2,3),true) ((3,2),true) (good_php_transport p5_02341 p4_1302 RUPResearch.KernelBase.u2149581322 a137473032328 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473032352 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473032352) ((2,3),true) ((3,2),true) (good_php_transport p5_04321 p4_2301 RUPResearch.KernelBase.u2149581322 a137473032352 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473032320 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137473032320 a137473032832 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473032832) ((2,3),true) ((3,2),true) (good_php_transport p5_13240 p4_0123 RUPResearch.KernelBase.u550293209602 a137473032832 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473034368 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473034368) ((2,3),true) ((3,2),true) (good_php_transport p5_12340 p4_1023 RUPResearch.KernelBase.u550293209602 a137473034368 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473040512 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473040512) ((2,3),true) ((3,2),true) (good_php_transport p5_14320 p4_2013 RUPResearch.KernelBase.u550293209602 a137473040512 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473065088 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473065088) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_3012 RUPResearch.KernelBase.u550293209602 a137473065088 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473163392 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137473163392) ((2,3),true) ((3,2),true) (good_php_transport p5_23401 p4_0123 RUPResearch.KernelBase.u2149581322 a137473163392 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473032320 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137473032320 a137475129472 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137475129472) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_2103 RUPResearch.KernelBase.u2149581322 a137475129472 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137481420928 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137481420928) ((3,2),true) ((3,3),true) (good_php_transport p5_20341 p4_3102 RUPResearch.KernelBase.u2149581322 a137481420928 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473032320 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137473032320 a137607250048 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137607250048) ((2,3),true) ((3,2),true) (good_php_transport p5_32401 p4_1023 RUPResearch.KernelBase.u2149581322 a137607250048 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a138009903232 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138009903232) ((2,3),true) ((3,3),true) (good_php_transport p5_34201 p4_2013 RUPResearch.KernelBase.u2149581322 a138009903232 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a139620515968 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139620515968) ((2,3),true) ((3,2),true) (good_php_transport p5_30241 p4_3012 RUPResearch.KernelBase.u2149581322 a139620515968 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a146062966912 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146062966912) ((2,3),true) ((3,2),true) (good_php_transport p5_43201 p4_0213 RUPResearch.KernelBase.u2149581322 a146062966912 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a171832770688 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171832770688) ((4,1),false) ((4,1),false) (good_php_transport p5_42301 p4_1203 RUPResearch.KernelBase.u2149581322 a171832770688 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137473032320 a137473032320 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137473032320 a687228846208 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687228846208) ((2,3),true) ((3,2),true) (good_php_transport p5_40321 p4_3201 RUPResearch.KernelBase.u2149581322 a687228846208 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a9127329920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127329922 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127329928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127329952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127330432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127331968 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127338112 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127362688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,1),false),((3,2),false),((4,0),false)}

def a9127460992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((3,2),false),((4,0),false)}

def a9129427072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,2),false),((3,2),false),((4,0),false)}

def a9135718528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((2,3),false),((3,2),false),((4,0),false)}

def a9160884352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false)}

def a9261547648 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false)}

def a11274813568 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,2),false),((3,3),false),((4,0),false)}

def a43487068288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,2),false),((4,0),false),((4,1),false)}

def a146566283392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,2),false),((4,0),false),((4,2),false)}

def a558883143808 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,1),false),((3,2),false),((4,0),false),((4,3),false)}

theorem r29 : RobS (insert first (PHP 5 4)) 1 (↑a9127329920 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a9127329920 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a9127329920 a9127329922 (by decide +kernel) (good_php_insert_witness (C := first) (U := a9127329922) ((2,3),true) ((3,3),true) (good_php_transport p5_04231 p4_0312 RUPResearch.KernelBase.u2149581322 a9127329922 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a9127329920 a9127329922 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9127329922) ((2,3),true) ((3,3),true) (good_php_transport p5_04231 p4_0312 RUPResearch.KernelBase.u2149581322 a9127329922 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a9127329928 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9127329928) ((2,3),true) ((3,3),true) (good_php_transport p5_02431 p4_1302 RUPResearch.KernelBase.u2149581322 a9127329928 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a9127329952 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9127329952) ((2,3),true) ((3,3),true) (good_php_transport p5_03421 p4_2301 RUPResearch.KernelBase.u2149581322 a9127329952 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a9127329920 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9127329920 a9127330432 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9127330432) ((2,3),true) ((3,3),true) (good_php_transport p5_14230 p4_0123 RUPResearch.KernelBase.u550293209602 a9127330432 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a9127331968 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9127331968) ((2,3),true) ((3,3),true) (good_php_transport p5_12430 p4_1023 RUPResearch.KernelBase.u550293209602 a9127331968 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a9127338112 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9127338112) ((2,3),true) ((3,3),true) (good_php_transport p5_13420 p4_2013 RUPResearch.KernelBase.u550293209602 a9127338112 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a9127362688 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9127362688) ((2,3),true) ((3,3),true) (good_php_transport p5_01423 p4_3012 RUPResearch.KernelBase.u550293209602 a9127362688 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a9127460992 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9127460992) ((2,3),true) ((3,3),true) (good_php_transport p5_24301 p4_0123 RUPResearch.KernelBase.u2149581322 a9127460992 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a9127329920 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9127329920 a9129427072 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9129427072) ((2,3),true) ((3,3),true) (good_php_transport p5_23401 p4_2103 RUPResearch.KernelBase.u2149581322 a9129427072 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a9135718528 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9135718528) ((3,3),true) ((4,1),false) (good_php_transport p5_20431 p4_3102 RUPResearch.KernelBase.u2149581322 a9135718528 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a9160884352 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9160884352) ((2,3),true) ((3,3),true) (good_php_transport p5_34201 p4_0213 RUPResearch.KernelBase.u2149581322 a9160884352 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a9261547648 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a9261547648) ((2,3),true) ((3,3),true) (good_php_transport p5_32401 p4_1203 RUPResearch.KernelBase.u2149581322 a9261547648 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a9127329920 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9127329920 a11274813568 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a11274813568) ((2,3),true) ((4,1),false) (good_php_transport p5_30421 p4_3201 RUPResearch.KernelBase.u2149581322 a11274813568 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a9127329920 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9127329920 a43487068288 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a43487068288) ((4,1),false) ((4,1),false) (good_php_transport p5_42301 p4_1023 RUPResearch.KernelBase.u2149581322 a43487068288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a146566283392 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146566283392) ((2,3),true) ((3,3),true) (good_php_transport p5_43201 p4_2013 RUPResearch.KernelBase.u2149581322 a146566283392 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a9127329920 a558883143808 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558883143808) ((2,3),true) ((3,3),true) (good_php_transport p5_40231 p4_3012 RUPResearch.KernelBase.u2149581322 a558883143808 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a137573302400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573302402 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573302408 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573302432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573302912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573304448 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573310592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573335168 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,0),false),((3,1),false),((4,2),false)}

def a137573826688 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,1),false),((3,1),false),((4,2),false)}

def a137575399552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,2),false),((3,1),false),((4,2),false)}

def a137581691008 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((3,1),false),((4,2),false)}

def a137606856832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,0),false),((3,1),false),((4,2),false)}

def a138110173312 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((3,2),false),((4,2),false)}

def a139720786048 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((3,3),false),((4,2),false)}

def a146163236992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((4,0),false),((4,2),false)}

def a171933040768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((4,1),false),((4,2),false)}

def a687329116288 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((3,1),false),((4,2),false),((4,3),false)}

theorem r30 : RobS (insert first (PHP 5 4)) 1 (↑a137573302400 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a137573302400 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137573302400 a137573302402 (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573302402) ((2,3),true) ((3,2),true) (good_php_transport p5_02341 p4_0312 RUPResearch.KernelBase.u2149581322 a137573302402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137573302400 a137573302402 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573302402) ((2,3),true) ((3,2),true) (good_php_transport p5_02341 p4_0312 RUPResearch.KernelBase.u2149581322 a137573302402 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137573302408 ((0,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573302408) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_1302 RUPResearch.KernelBase.u2149581322 a137573302408 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137573302432 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573302432) ((2,3),true) ((3,2),true) (good_php_transport p5_04231 p4_2301 RUPResearch.KernelBase.u2149581322 a137573302432 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137573302400 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573302400 a137573302912 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573302912) ((2,3),true) ((3,2),true) (good_php_transport p5_12340 p4_0123 RUPResearch.KernelBase.u550293209602 a137573302912 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137573304448 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573304448) ((2,3),true) ((3,2),true) (good_php_transport p5_13240 p4_1023 RUPResearch.KernelBase.u550293209602 a137573304448 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137573310592 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573310592) ((2,3),true) ((3,2),true) (good_php_transport p5_14230 p4_2013 RUPResearch.KernelBase.u550293209602 a137573310592 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137573335168 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573335168) ((2,3),true) ((3,2),true) (good_php_transport p5_01234 p4_3012 RUPResearch.KernelBase.u550293209602 a137573335168 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137573302400 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573302400 a137573826688 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137573826688) ((2,3),true) ((3,2),true) (good_php_transport p5_23401 p4_1023 RUPResearch.KernelBase.u2149581322 a137573826688 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137575399552 ((2,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137575399552) ((2,3),true) ((3,2),true) (good_php_transport p5_24301 p4_2013 RUPResearch.KernelBase.u2149581322 a137575399552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137581691008 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137581691008) ((3,2),true) ((3,3),true) (good_php_transport p5_20341 p4_3012 RUPResearch.KernelBase.u2149581322 a137581691008 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137606856832 ((3,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a137606856832) ((2,3),true) ((3,2),true) (good_php_transport p5_32401 p4_0123 RUPResearch.KernelBase.u2149581322 a137606856832 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137573302400 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573302400 a138110173312 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a138110173312) ((2,3),true) ((3,3),true) (good_php_transport p5_34201 p4_2103 RUPResearch.KernelBase.u2149581322 a138110173312 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a139720786048 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a139720786048) ((2,3),true) ((3,2),true) (good_php_transport p5_30241 p4_3102 RUPResearch.KernelBase.u2149581322 a139720786048 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a146163236992 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a146163236992) ((2,3),true) ((3,2),true) (good_php_transport p5_42301 p4_0213 RUPResearch.KernelBase.u2149581322 a146163236992 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a171933040768 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a171933040768) ((4,1),false) ((4,1),false) (good_php_transport p5_43201 p4_1203 RUPResearch.KernelBase.u2149581322 a171933040768 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a137573302400 a137573302400 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573302400 a687329116288 ((4,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687329116288) ((2,3),true) ((3,2),true) (good_php_transport p5_40231 p4_3201 RUPResearch.KernelBase.u2149581322 a687329116288 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))

def a549791465480 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791465482 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791465512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791465608 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791465992 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791467528 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791473672 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791498248 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,3),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791596552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((2,2),false),((3,0),false),((4,3),false)}

def a549791989768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,1),false),((2,2),false),((3,0),false),((4,3),false)}

def a549799854088 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((3,0),false),((4,3),false)}

def a549925683208 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((3,1),false),((4,3),false)}

def a550328336392 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((3,2),false),((4,3),false)}

def a551938949128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((3,3),false),((4,3),false)}

def a558381400072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((4,0),false),((4,3),false)}

def a584151203848 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((4,1),false),((4,3),false)}

def a687230418952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((4,2),false),((4,3),false)}

theorem r31 : RobS (insert first (PHP 5 4)) 1 (↑a549791465480 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 0 (↑a549791465480 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549791465480 a549791465482 (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791465482) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_0123 RUPResearch.KernelBase.u2149581322 a549791465482 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549791465480 a549791465482 ((0,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791465482) ((2,3),true) ((3,2),true) (good_php_transport p5_03241 p4_0123 RUPResearch.KernelBase.u2149581322 a549791465482 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791465480 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549791465480 a549791465512 ((0,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791465512) ((2,3),true) ((3,2),true) (good_php_transport p5_02341 p4_2103 RUPResearch.KernelBase.u2149581322 a549791465512 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791465608 ((0,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791465608) ((2,3),true) ((3,2),true) (good_php_transport p5_04321 p4_3102 RUPResearch.KernelBase.u2149581322 a549791465608 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791465992 ((1,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791465992) ((2,3),true) ((3,2),true) (good_php_transport p5_13024 p4_0123 RUPResearch.KernelBase.u550293209602 a549791465992 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791467528 ((1,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791467528) ((2,3),true) ((3,2),true) (good_php_transport p5_01324 p4_1023 RUPResearch.KernelBase.u550293209602 a549791467528 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791473672 ((1,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791473672) ((2,3),true) ((3,2),true) (good_php_transport p5_12304 p4_2013 RUPResearch.KernelBase.u550293209602 a549791473672 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791498248 ((1,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791498248) ((2,3),true) ((3,2),true) (good_php_transport p5_14302 p4_3012 RUPResearch.KernelBase.u550293209602 a549791498248 (by decide +kernel) RUPResearch.KernelBase.good550293209602) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791596552 ((2,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791596552) ((2,3),true) ((3,2),true) (good_php_transport p5_23041 p4_0213 RUPResearch.KernelBase.u2149581322 a549791596552 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791989768 ((2,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549791989768) ((2,3),true) ((3,2),true) (good_php_transport p5_20341 p4_1203 RUPResearch.KernelBase.u2149581322 a549791989768 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791465480 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549791465480 a549799854088 ((2,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549799854088) ((3,2),true) ((3,3),true) (good_php_transport p5_24301 p4_3201 RUPResearch.KernelBase.u2149581322 a549799854088 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791465480 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549791465480 a549925683208 ((3,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a549925683208) ((2,3),true) ((3,2),true) (good_php_transport p5_30241 p4_1023 RUPResearch.KernelBase.u2149581322 a549925683208 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a550328336392 ((3,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a550328336392) ((2,3),true) ((3,3),true) (good_php_transport p5_32041 p4_2013 RUPResearch.KernelBase.u2149581322 a550328336392 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a551938949128 ((3,3),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a551938949128) ((2,3),true) ((3,2),true) (good_php_transport p5_34021 p4_3012 RUPResearch.KernelBase.u2149581322 a551938949128 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a558381400072 ((4,0),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a558381400072) ((2,3),true) ((3,2),true) (good_php_transport p5_43021 p4_0312 RUPResearch.KernelBase.u2149581322 a558381400072 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a584151203848 ((4,1),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a584151203848) ((4,1),false) ((4,1),false) (good_php_transport p5_40321 p4_1302 RUPResearch.KernelBase.u2149581322 a584151203848 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a687230418952 ((4,2),false) (by decide +kernel) (by decide +kernel) (good_php_insert_witness (C := first) (U := a687230418952) ((2,3),true) ((3,2),true) (good_php_transport p5_42301 p4_2301 RUPResearch.KernelBase.u2149581322 a687230418952 (by decide +kernel) RUPResearch.KernelBase.good2149581322) (by decide +kernel)))
  · exact Or.inl (branch_weaken a549791465480 a549791465480 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

#print axioms r31

end RUPResearch.KernelDominance7
