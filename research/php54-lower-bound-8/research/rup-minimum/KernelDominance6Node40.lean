import KernelDominance6Node39

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a2097152 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false)}

def a2097664 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false)}

def a2099200 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false)}

def a2105344 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false)}

def a2129920 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false)}

theorem r640 : RobS (insert first (PHP 5 4)) 4 (↑a2097152 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a2097152 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2097152 a2097154 (by decide +kernel) r619)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2097152 a2097154 ((0,0),false) (by decide +kernel) (by decide +kernel) r619)
  · exact Or.inl (branch_weaken a2097152 a2097160 ((0,1),false) (by decide +kernel) (by decide +kernel) r617)
  · exact Or.inl (branch_weaken a2097152 a2097184 ((0,2),false) (by decide +kernel) (by decide +kernel) r606)
  · exact Or.inl (branch_weaken a2097152 a2097280 ((0,3),false) (by decide +kernel) (by decide +kernel) r607)
  · exact Or.inl (branch_weaken a2097152 a2097664 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2097154 a2097664 (by decide +kernel) (by decide +kernel) r619))
  · exact Or.inl (branch_weaken a2097152 a2099200 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2097160 a2099200 (by decide +kernel) (by decide +kernel) r617))
  · exact Or.inl (branch_weaken a2097152 a2105344 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2097184 a2105344 (by decide +kernel) (by decide +kernel) r606))
  · exact Or.inl (branch_weaken a2097152 a2129920 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2097280 a2129920 (by decide +kernel) (by decide +kernel) r607))
  · exact Or.inl (branch_weaken a2097152 a2228224 ((2,0),false) (by decide +kernel) (by decide +kernel) r545)
  · exact Or.inl (branch_weaken a2097152 a2621440 ((2,1),false) (by decide +kernel) (by decide +kernel) r543)
  · exact Or.inl (branch_weaken a2097152 a2097152 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097152 a10485760 ((2,3),false) (by decide +kernel) (by decide +kernel) r541)
  · exact Or.inl (branch_weaken a2097152 a35651584 ((3,0),false) (by decide +kernel) (by decide +kernel) r561)
  · exact Or.inl (branch_weaken a2097152 a136314880 ((3,1),false) (by decide +kernel) (by decide +kernel) r559)
  · exact Or.inl (branch_weaken a2097152 a538968064 ((3,2),false) (by decide +kernel) (by decide +kernel) r555)
  · exact Or.inl (branch_weaken a2097152 a2149580800 ((3,3),false) (by decide +kernel) (by decide +kernel) r556)
  · exact Or.inl (branch_weaken a2097152 a8592031744 ((4,0),false) (by decide +kernel) (by decide +kernel) r540)
  · exact Or.inl (branch_weaken a2097152 a34361835520 ((4,1),false) (by decide +kernel) (by decide +kernel) r539)
  · exact Or.inl (branch_weaken a2097152 a137441050624 ((4,2),false) (by decide +kernel) (by decide +kernel) r537)
  · exact Or.inl (branch_weaken a2097152 a549757911040 ((4,3),false) (by decide +kernel) (by decide +kernel) r538)

def a524288 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false)}

def a524800 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false)}

def a526336 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false)}

def a532480 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false)}

def a557056 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false)}

theorem r641 : RobS (insert first (PHP 5 4)) 4 (↑a524288 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a524288 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524288 a524290 (by decide +kernel) r620)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524288 a524290 ((0,0),false) (by decide +kernel) (by decide +kernel) r620)
  · exact Or.inl (branch_weaken a524288 a524296 ((0,1),false) (by decide +kernel) (by decide +kernel) r613)
  · exact Or.inl (branch_weaken a524288 a524320 ((0,2),false) (by decide +kernel) (by decide +kernel) r610)
  · exact Or.inl (branch_weaken a524288 a524416 ((0,3),false) (by decide +kernel) (by decide +kernel) r609)
  · exact Or.inl (branch_weaken a524288 a524800 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a524290 a524800 (by decide +kernel) (by decide +kernel) r620))
  · exact Or.inl (branch_weaken a524288 a526336 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a524296 a526336 (by decide +kernel) (by decide +kernel) r613))
  · exact Or.inl (branch_weaken a524288 a532480 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a524320 a532480 (by decide +kernel) (by decide +kernel) r610))
  · exact Or.inl (branch_weaken a524288 a557056 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a524416 a557056 (by decide +kernel) (by decide +kernel) r609))
  · exact Or.inl (branch_weaken a524288 a655360 ((2,0),false) (by decide +kernel) (by decide +kernel) r546)
  · exact Or.inl (branch_weaken a524288 a524288 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524288 a2621440 ((2,2),false) (by decide +kernel) (by decide +kernel) r543)
  · exact Or.inl (branch_weaken a524288 a8912896 ((2,3),false) (by decide +kernel) (by decide +kernel) r542)
  · exact Or.inl (branch_weaken a524288 a34078720 ((3,0),false) (by decide +kernel) (by decide +kernel) r562)
  · exact Or.inl (branch_weaken a524288 a134742016 ((3,1),false) (by decide +kernel) (by decide +kernel) r557)
  · exact Or.inl (branch_weaken a524288 a537395200 ((3,2),false) (by decide +kernel) (by decide +kernel) r560)
  · exact Or.inl (branch_weaken a524288 a2148007936 ((3,3),false) (by decide +kernel) (by decide +kernel) r558)
  · exact Or.inl (branch_weaken a524288 a8590458880 ((4,0),false) (by decide +kernel) (by decide +kernel) r553)
  · exact Or.inl (branch_weaken a524288 a34360262656 ((4,1),false) (by decide +kernel) (by decide +kernel) r551)
  · exact Or.inl (branch_weaken a524288 a137439477760 ((4,2),false) (by decide +kernel) (by decide +kernel) r548)
  · exact Or.inl (branch_weaken a524288 a549756338176 ((4,3),false) (by decide +kernel) (by decide +kernel) r547)

def a131072 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false)}

def a131584 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false)}

def a133120 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false)}

def a139264 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false)}

def a163840 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false)}

theorem r642 : RobS (insert first (PHP 5 4)) 4 (↑a131072 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a131072 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a131072 a131074 (by decide +kernel) r614)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a131072 a131074 ((0,0),false) (by decide +kernel) (by decide +kernel) r614)
  · exact Or.inl (branch_weaken a131072 a131080 ((0,1),false) (by decide +kernel) (by decide +kernel) r618)
  · exact Or.inl (branch_weaken a131072 a131104 ((0,2),false) (by decide +kernel) (by decide +kernel) r612)
  · exact Or.inl (branch_weaken a131072 a131200 ((0,3),false) (by decide +kernel) (by decide +kernel) r611)
  · exact Or.inl (branch_weaken a131072 a131584 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a131074 a131584 (by decide +kernel) (by decide +kernel) r614))
  · exact Or.inl (branch_weaken a131072 a133120 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a131080 a133120 (by decide +kernel) (by decide +kernel) r618))
  · exact Or.inl (branch_weaken a131072 a139264 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a131104 a139264 (by decide +kernel) (by decide +kernel) r612))
  · exact Or.inl (branch_weaken a131072 a163840 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a131200 a163840 (by decide +kernel) (by decide +kernel) r611))
  · exact Or.inl (branch_weaken a131072 a131072 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131072 a655360 ((2,1),false) (by decide +kernel) (by decide +kernel) r546)
  · exact Or.inl (branch_weaken a131072 a2228224 ((2,2),false) (by decide +kernel) (by decide +kernel) r545)
  · exact Or.inl (branch_weaken a131072 a8519680 ((2,3),false) (by decide +kernel) (by decide +kernel) r544)
  · exact Or.inl (branch_weaken a131072 a33685504 ((3,0),false) (by decide +kernel) (by decide +kernel) r563)
  · exact Or.inl (branch_weaken a131072 a134348800 ((3,1),false) (by decide +kernel) (by decide +kernel) r566)
  · exact Or.inl (branch_weaken a131072 a537001984 ((3,2),false) (by decide +kernel) (by decide +kernel) r565)
  · exact Or.inl (branch_weaken a131072 a2147614720 ((3,3),false) (by decide +kernel) (by decide +kernel) r564)
  · exact Or.inl (branch_weaken a131072 a8590065664 ((4,0),false) (by decide +kernel) (by decide +kernel) r552)
  · exact Or.inl (branch_weaken a131072 a34359869440 ((4,1),false) (by decide +kernel) (by decide +kernel) r554)
  · exact Or.inl (branch_weaken a131072 a137439084544 ((4,2),false) (by decide +kernel) (by decide +kernel) r550)
  · exact Or.inl (branch_weaken a131072 a549755944960 ((4,3),false) (by decide +kernel) (by decide +kernel) r549)

def a128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false)}

def a640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false)}

def a2176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false)}

def a8320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false)}

theorem r643 : RobS (insert first (PHP 5 4)) 4 (↑a128 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a128 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a128 a130 (by decide +kernel) r582)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a128 a130 ((0,0),false) (by decide +kernel) (by decide +kernel) r582)
  · exact Or.inl (branch_weaken a128 a136 ((0,1),false) (by decide +kernel) (by decide +kernel) r580)
  · exact Or.inl (branch_weaken a128 a160 ((0,2),false) (by decide +kernel) (by decide +kernel) r579)
  · exact Or.inl (branch_weaken a128 a128 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a128 a640 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a32770 a640 (by decide +kernel) (by decide +kernel) r624))
  · exact Or.inl (branch_weaken a128 a2176 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a32776 a2176 (by decide +kernel) (by decide +kernel) r623))
  · exact Or.inl (branch_weaken a128 a8320 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a32800 a8320 (by decide +kernel) (by decide +kernel) r622))
  · exact Or.inl (branch_weaken a128 a32896 ((1,3),false) (by decide +kernel) (by decide +kernel) r621)
  · exact Or.inl (branch_weaken a128 a131200 ((2,0),false) (by decide +kernel) (by decide +kernel) r611)
  · exact Or.inl (branch_weaken a128 a524416 ((2,1),false) (by decide +kernel) (by decide +kernel) r609)
  · exact Or.inl (branch_weaken a128 a2097280 ((2,2),false) (by decide +kernel) (by decide +kernel) r607)
  · exact Or.inl (branch_weaken a128 a8388736 ((2,3),false) (by decide +kernel) (by decide +kernel) r605)
  · exact Or.inl (branch_weaken a128 a33554560 ((3,0),false) (by decide +kernel) (by decide +kernel) r574)
  · exact Or.inl (branch_weaken a128 a134217856 ((3,1),false) (by decide +kernel) (by decide +kernel) r573)
  · exact Or.inl (branch_weaken a128 a536871040 ((3,2),false) (by decide +kernel) (by decide +kernel) r572)
  · exact Or.inl (branch_weaken a128 a2147483776 ((3,3),false) (by decide +kernel) (by decide +kernel) r571)
  · exact Or.inl (branch_weaken a128 a8589934720 ((4,0),false) (by decide +kernel) (by decide +kernel) r570)
  · exact Or.inl (branch_weaken a128 a34359738496 ((4,1),false) (by decide +kernel) (by decide +kernel) r569)
  · exact Or.inl (branch_weaken a128 a137438953600 ((4,2),false) (by decide +kernel) (by decide +kernel) r568)
  · exact Or.inl (branch_weaken a128 a549755814016 ((4,3),false) (by decide +kernel) (by decide +kernel) r567)

def a32 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false)}

def a544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false)}

def a2080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false)}

theorem r644 : RobS (insert first (PHP 5 4)) 4 (↑a32 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a32 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32 a34 (by decide +kernel) r583)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32 a34 ((0,0),false) (by decide +kernel) (by decide +kernel) r583)
  · exact Or.inl (branch_weaken a32 a40 ((0,1),false) (by decide +kernel) (by decide +kernel) r581)
  · exact Or.inl (branch_weaken a32 a32 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32 a160 ((0,3),false) (by decide +kernel) (by decide +kernel) r579)
  · exact Or.inl (branch_weaken a32 a544 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8194 a544 (by decide +kernel) (by decide +kernel) r627))
  · exact Or.inl (branch_weaken a32 a2080 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8200 a2080 (by decide +kernel) (by decide +kernel) r626))
  · exact Or.inl (branch_weaken a32 a8224 ((1,2),false) (by decide +kernel) (by decide +kernel) r625)
  · exact Or.inl (branch_weaken a32 a32800 ((1,3),false) (by decide +kernel) (by decide +kernel) r622)
  · exact Or.inl (branch_weaken a32 a131104 ((2,0),false) (by decide +kernel) (by decide +kernel) r612)
  · exact Or.inl (branch_weaken a32 a524320 ((2,1),false) (by decide +kernel) (by decide +kernel) r610)
  · exact Or.inl (branch_weaken a32 a2097184 ((2,2),false) (by decide +kernel) (by decide +kernel) r606)
  · exact Or.inl (branch_weaken a32 a8388640 ((2,3),false) (by decide +kernel) (by decide +kernel) r608)
  · exact Or.inl (branch_weaken a32 a33554464 ((3,0),false) (by decide +kernel) (by decide +kernel) r600)
  · exact Or.inl (branch_weaken a32 a134217760 ((3,1),false) (by decide +kernel) (by decide +kernel) r598)
  · exact Or.inl (branch_weaken a32 a536870944 ((3,2),false) (by decide +kernel) (by decide +kernel) r596)
  · exact Or.inl (branch_weaken a32 a2147483680 ((3,3),false) (by decide +kernel) (by decide +kernel) r593)
  · exact Or.inl (branch_weaken a32 a8589934624 ((4,0),false) (by decide +kernel) (by decide +kernel) r578)
  · exact Or.inl (branch_weaken a32 a34359738400 ((4,1),false) (by decide +kernel) (by decide +kernel) r577)
  · exact Or.inl (branch_weaken a32 a137438953504 ((4,2),false) (by decide +kernel) (by decide +kernel) r576)
  · exact Or.inl (branch_weaken a32 a549755813920 ((4,3),false) (by decide +kernel) (by decide +kernel) r575)

def a8 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false)}

def a520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false)}

theorem r645 : RobS (insert first (PHP 5 4)) 4 (↑a8 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a8 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8 a10 (by decide +kernel) r584)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8 a10 ((0,0),false) (by decide +kernel) (by decide +kernel) r584)
  · exact Or.inl (branch_weaken a8 a8 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8 a40 ((0,2),false) (by decide +kernel) (by decide +kernel) r581)
  · exact Or.inl (branch_weaken a8 a136 ((0,3),false) (by decide +kernel) (by decide +kernel) r580)
  · exact Or.inl (branch_weaken a8 a520 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2050 a520 (by decide +kernel) (by decide +kernel) r629))
  · exact Or.inl (branch_weaken a8 a2056 ((1,1),false) (by decide +kernel) (by decide +kernel) r628)
  · exact Or.inl (branch_weaken a8 a8200 ((1,2),false) (by decide +kernel) (by decide +kernel) r626)
  · exact Or.inl (branch_weaken a8 a32776 ((1,3),false) (by decide +kernel) (by decide +kernel) r623)
  · exact Or.inl (branch_weaken a8 a131080 ((2,0),false) (by decide +kernel) (by decide +kernel) r618)
  · exact Or.inl (branch_weaken a8 a524296 ((2,1),false) (by decide +kernel) (by decide +kernel) r613)
  · exact Or.inl (branch_weaken a8 a2097160 ((2,2),false) (by decide +kernel) (by decide +kernel) r617)
  · exact Or.inl (branch_weaken a8 a8388616 ((2,3),false) (by decide +kernel) (by decide +kernel) r615)
  · exact Or.inl (branch_weaken a8 a33554440 ((3,0),false) (by decide +kernel) (by decide +kernel) r601)
  · exact Or.inl (branch_weaken a8 a134217736 ((3,1),false) (by decide +kernel) (by decide +kernel) r597)
  · exact Or.inl (branch_weaken a8 a536870920 ((3,2),false) (by decide +kernel) (by decide +kernel) r599)
  · exact Or.inl (branch_weaken a8 a2147483656 ((3,3),false) (by decide +kernel) (by decide +kernel) r594)
  · exact Or.inl (branch_weaken a8 a8589934600 ((4,0),false) (by decide +kernel) (by decide +kernel) r591)
  · exact Or.inl (branch_weaken a8 a34359738376 ((4,1),false) (by decide +kernel) (by decide +kernel) r589)
  · exact Or.inl (branch_weaken a8 a137438953480 ((4,2),false) (by decide +kernel) (by decide +kernel) r587)
  · exact Or.inl (branch_weaken a8 a549755813896 ((4,3),false) (by decide +kernel) (by decide +kernel) r585)

def a2 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false)}

theorem r646 : RobS (insert first (PHP 5 4)) 4 (↑a2 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a2 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2 a10 (by decide +kernel) r584)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2 a2 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2 a10 ((0,1),false) (by decide +kernel) (by decide +kernel) r584)
  · exact Or.inl (branch_weaken a2 a34 ((0,2),false) (by decide +kernel) (by decide +kernel) r583)
  · exact Or.inl (branch_weaken a2 a130 ((0,3),false) (by decide +kernel) (by decide +kernel) r582)
  · exact Or.inl (branch_weaken a2 a514 ((1,0),false) (by decide +kernel) (by decide +kernel) r630)
  · exact Or.inl (branch_weaken a2 a2050 ((1,1),false) (by decide +kernel) (by decide +kernel) r629)
  · exact Or.inl (branch_weaken a2 a8194 ((1,2),false) (by decide +kernel) (by decide +kernel) r627)
  · exact Or.inl (branch_weaken a2 a32770 ((1,3),false) (by decide +kernel) (by decide +kernel) r624)
  · exact Or.inl (branch_weaken a2 a131074 ((2,0),false) (by decide +kernel) (by decide +kernel) r614)
  · exact Or.inl (branch_weaken a2 a524290 ((2,1),false) (by decide +kernel) (by decide +kernel) r620)
  · exact Or.inl (branch_weaken a2 a2097154 ((2,2),false) (by decide +kernel) (by decide +kernel) r619)
  · exact Or.inl (branch_weaken a2 a8388610 ((2,3),false) (by decide +kernel) (by decide +kernel) r616)
  · exact Or.inl (branch_weaken a2 a33554434 ((3,0),false) (by decide +kernel) (by decide +kernel) r602)
  · exact Or.inl (branch_weaken a2 a134217730 ((3,1),false) (by decide +kernel) (by decide +kernel) r604)
  · exact Or.inl (branch_weaken a2 a536870914 ((3,2),false) (by decide +kernel) (by decide +kernel) r603)
  · exact Or.inl (branch_weaken a2 a2147483650 ((3,3),false) (by decide +kernel) (by decide +kernel) r595)
  · exact Or.inl (branch_weaken a2 a8589934594 ((4,0),false) (by decide +kernel) (by decide +kernel) r590)
  · exact Or.inl (branch_weaken a2 a34359738370 ((4,1),false) (by decide +kernel) (by decide +kernel) r592)
  · exact Or.inl (branch_weaken a2 a137438953474 ((4,2),false) (by decide +kernel) (by decide +kernel) r588)
  · exact Or.inl (branch_weaken a2 a549755813890 ((4,3),false) (by decide +kernel) (by decide +kernel) r586)

def a0 : Finset (Literal (Fin 5 × Fin 4)) := ∅

def a512 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false)}

def a2048 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false)}

def a8192 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false)}

def a32768 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false)}

theorem r647 : RobS (insert first (PHP 5 4)) 5 (↑a0 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 4 (↑a0 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a0 a2 (by decide +kernel) r646)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a0 a2 ((0,0),false) (by decide +kernel) (by decide +kernel) r646)
  · exact Or.inl (branch_weaken a0 a8 ((0,1),false) (by decide +kernel) (by decide +kernel) r645)
  · exact Or.inl (branch_weaken a0 a32 ((0,2),false) (by decide +kernel) (by decide +kernel) r644)
  · exact Or.inl (branch_weaken a0 a128 ((0,3),false) (by decide +kernel) (by decide +kernel) r643)
  · exact Or.inl (branch_weaken a0 a512 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2 a512 (by decide +kernel) (by decide +kernel) r646))
  · exact Or.inl (branch_weaken a0 a2048 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8 a2048 (by decide +kernel) (by decide +kernel) r645))
  · exact Or.inl (branch_weaken a0 a8192 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a32 a8192 (by decide +kernel) (by decide +kernel) r644))
  · exact Or.inl (branch_weaken a0 a32768 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a128 a32768 (by decide +kernel) (by decide +kernel) r643))
  · exact Or.inl (branch_weaken a0 a131072 ((2,0),false) (by decide +kernel) (by decide +kernel) r642)
  · exact Or.inl (branch_weaken a0 a524288 ((2,1),false) (by decide +kernel) (by decide +kernel) r641)
  · exact Or.inl (branch_weaken a0 a2097152 ((2,2),false) (by decide +kernel) (by decide +kernel) r640)
  · exact Or.inl (branch_weaken a0 a8388608 ((2,3),false) (by decide +kernel) (by decide +kernel) r639)
  · exact Or.inl (branch_weaken a0 a33554432 ((3,0),false) (by decide +kernel) (by decide +kernel) r638)
  · exact Or.inl (branch_weaken a0 a134217728 ((3,1),false) (by decide +kernel) (by decide +kernel) r637)
  · exact Or.inl (branch_weaken a0 a536870912 ((3,2),false) (by decide +kernel) (by decide +kernel) r636)
  · exact Or.inl (branch_weaken a0 a2147483648 ((3,3),false) (by decide +kernel) (by decide +kernel) r635)
  · exact Or.inl (branch_weaken a0 a8589934592 ((4,0),false) (by decide +kernel) (by decide +kernel) r634)
  · exact Or.inl (branch_weaken a0 a34359738368 ((4,1),false) (by decide +kernel) (by decide +kernel) r633)
  · exact Or.inl (branch_weaken a0 a137438953472 ((4,2),false) (by decide +kernel) (by decide +kernel) r632)
  · exact Or.inl (branch_weaken a0 a549755813888 ((4,3),false) (by decide +kernel) (by decide +kernel) r631)

#print axioms r647

end RUPResearch.KernelDominance6
