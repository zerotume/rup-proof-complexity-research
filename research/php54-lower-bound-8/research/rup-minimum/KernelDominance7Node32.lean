import KernelDominance7Node31

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a134217728 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false)}

def a134218240 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,1),false)}

def a134219776 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,1),false)}

def a134225920 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,1),false)}

def a134250496 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,1),false)}

def a34493956096 : Finset (Literal (Fin 5 × Fin 4)) := {((3,1),false),((4,1),false)}

theorem r512 : RobS (insert first (PHP 5 4)) 4 (↑a134217728 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a134217728 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217728 a134217730 (by decide +kernel) r477)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217728 a134217730 ((0,0),false) (by decide +kernel) (by decide +kernel) r477)
  · exact Or.inl (branch_weaken a134217728 a134217736 ((0,1),false) (by decide +kernel) (by decide +kernel) r473)
  · exact Or.inl (branch_weaken a134217728 a134217760 ((0,2),false) (by decide +kernel) (by decide +kernel) r476)
  · exact Or.inl (branch_weaken a134217728 a134217856 ((0,3),false) (by decide +kernel) (by decide +kernel) r452)
  · exact Or.inl (branch_weaken a134217728 a134218240 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134217730 a134218240 (by decide +kernel) (by decide +kernel) r477))
  · exact Or.inl (branch_weaken a134217728 a134219776 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134217736 a134219776 (by decide +kernel) (by decide +kernel) r473))
  · exact Or.inl (branch_weaken a134217728 a134225920 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134217760 a134225920 (by decide +kernel) (by decide +kernel) r476))
  · exact Or.inl (branch_weaken a134217728 a134250496 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a134217856 a134250496 (by decide +kernel) (by decide +kernel) r452))
  · exact Or.inl (branch_weaken a134217728 a134348800 ((2,0),false) (by decide +kernel) (by decide +kernel) r429)
  · exact Or.inl (branch_weaken a134217728 a134742016 ((2,1),false) (by decide +kernel) (by decide +kernel) r414)
  · exact Or.inl (branch_weaken a134217728 a136314880 ((2,2),false) (by decide +kernel) (by decide +kernel) r428)
  · exact Or.inl (branch_weaken a134217728 a142606336 ((2,3),false) (by decide +kernel) (by decide +kernel) r418)
  · exact Or.inl (branch_weaken a134217728 a167772160 ((3,0),false) (by decide +kernel) (by decide +kernel) r403)
  · exact Or.inl (branch_weaken a134217728 a134217728 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217728 a671088640 ((3,2),false) (by decide +kernel) (by decide +kernel) r401)
  · exact Or.inl (branch_weaken a134217728 a2281701376 ((3,3),false) (by decide +kernel) (by decide +kernel) r399)
  · exact Or.inl (branch_weaken a134217728 a8724152320 ((4,0),false) (by decide +kernel) (by decide +kernel) r413)
  · exact Or.inl (branch_weaken a134217728 a34493956096 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34493956096) (by decide +kernel) (transport p5_34012 p4_1023 a514 a34493956096 (by decide +kernel) RUPResearch.KernelBase.r39)))
  · exact Or.inl (branch_weaken a134217728 a137573171200 ((4,2),false) (by decide +kernel) (by decide +kernel) r410)
  · exact Or.inl (branch_weaken a134217728 a549890031616 ((4,3),false) (by decide +kernel) (by decide +kernel) r405)

def a536870912 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false)}

def a536871424 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,2),false)}

def a536872960 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,2),false)}

def a536879104 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,2),false)}

def a536903680 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,2),false)}

def a34896609280 : Finset (Literal (Fin 5 × Fin 4)) := {((3,2),false),((4,1),false)}

theorem r513 : RobS (insert first (PHP 5 4)) 4 (↑a536870912 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a536870912 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536870912 a536870914 (by decide +kernel) r481)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536870912 a536870914 ((0,0),false) (by decide +kernel) (by decide +kernel) r481)
  · exact Or.inl (branch_weaken a536870912 a536870920 ((0,1),false) (by decide +kernel) (by decide +kernel) r474)
  · exact Or.inl (branch_weaken a536870912 a536870944 ((0,2),false) (by decide +kernel) (by decide +kernel) r478)
  · exact Or.inl (branch_weaken a536870912 a536871040 ((0,3),false) (by decide +kernel) (by decide +kernel) r453)
  · exact Or.inl (branch_weaken a536870912 a536871424 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a536870914 a536871424 (by decide +kernel) (by decide +kernel) r481))
  · exact Or.inl (branch_weaken a536870912 a536872960 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a536870920 a536872960 (by decide +kernel) (by decide +kernel) r474))
  · exact Or.inl (branch_weaken a536870912 a536879104 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a536870944 a536879104 (by decide +kernel) (by decide +kernel) r478))
  · exact Or.inl (branch_weaken a536870912 a536903680 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a536871040 a536903680 (by decide +kernel) (by decide +kernel) r453))
  · exact Or.inl (branch_weaken a536870912 a537001984 ((2,0),false) (by decide +kernel) (by decide +kernel) r435)
  · exact Or.inl (branch_weaken a536870912 a537395200 ((2,1),false) (by decide +kernel) (by decide +kernel) r416)
  · exact Or.inl (branch_weaken a536870912 a538968064 ((2,2),false) (by decide +kernel) (by decide +kernel) r430)
  · exact Or.inl (branch_weaken a536870912 a545259520 ((2,3),false) (by decide +kernel) (by decide +kernel) r420)
  · exact Or.inl (branch_weaken a536870912 a570425344 ((3,0),false) (by decide +kernel) (by decide +kernel) r404)
  · exact Or.inl (branch_weaken a536870912 a671088640 ((3,1),false) (by decide +kernel) (by decide +kernel) r401)
  · exact Or.inl (branch_weaken a536870912 a536870912 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870912 a2684354560 ((3,3),false) (by decide +kernel) (by decide +kernel) r400)
  · exact Or.inl (branch_weaken a536870912 a9126805504 ((4,0),false) (by decide +kernel) (by decide +kernel) r409)
  · exact Or.inl (branch_weaken a536870912 a34896609280 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34896609280) (by decide +kernel) (transport p5_43012 p4_1203 a2050 a34896609280 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a536870912 a137975824384 ((4,2),false) (by decide +kernel) (by decide +kernel) r408)
  · exact Or.inl (branch_weaken a536870912 a550292684800 ((4,3),false) (by decide +kernel) (by decide +kernel) r406)

def a33554432 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false)}

def a33554944 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((3,0),false)}

def a33556480 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((3,0),false)}

def a33562624 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((3,0),false)}

def a33587200 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((3,0),false)}

def a34393292800 : Finset (Literal (Fin 5 × Fin 4)) := {((3,0),false),((4,1),false)}

theorem r514 : RobS (insert first (PHP 5 4)) 4 (↑a33554432 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a33554432 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554432 a33554434 (by decide +kernel) r479)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554432 a33554434 ((0,0),false) (by decide +kernel) (by decide +kernel) r479)
  · exact Or.inl (branch_weaken a33554432 a33554440 ((0,1),false) (by decide +kernel) (by decide +kernel) r475)
  · exact Or.inl (branch_weaken a33554432 a33554464 ((0,2),false) (by decide +kernel) (by decide +kernel) r480)
  · exact Or.inl (branch_weaken a33554432 a33554560 ((0,3),false) (by decide +kernel) (by decide +kernel) r454)
  · exact Or.inl (branch_weaken a33554432 a33554944 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a33554434 a33554944 (by decide +kernel) (by decide +kernel) r479))
  · exact Or.inl (branch_weaken a33554432 a33556480 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a33554440 a33556480 (by decide +kernel) (by decide +kernel) r475))
  · exact Or.inl (branch_weaken a33554432 a33562624 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a33554464 a33562624 (by decide +kernel) (by decide +kernel) r480))
  · exact Or.inl (branch_weaken a33554432 a33587200 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a33554560 a33587200 (by decide +kernel) (by decide +kernel) r454))
  · exact Or.inl (branch_weaken a33554432 a33685504 ((2,0),false) (by decide +kernel) (by decide +kernel) r432)
  · exact Or.inl (branch_weaken a33554432 a34078720 ((2,1),false) (by decide +kernel) (by decide +kernel) r417)
  · exact Or.inl (branch_weaken a33554432 a35651584 ((2,2),false) (by decide +kernel) (by decide +kernel) r434)
  · exact Or.inl (branch_weaken a33554432 a41943040 ((2,3),false) (by decide +kernel) (by decide +kernel) r421)
  · exact Or.inl (branch_weaken a33554432 a33554432 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554432 a167772160 ((3,1),false) (by decide +kernel) (by decide +kernel) r403)
  · exact Or.inl (branch_weaken a33554432 a570425344 ((3,2),false) (by decide +kernel) (by decide +kernel) r404)
  · exact Or.inl (branch_weaken a33554432 a2181038080 ((3,3),false) (by decide +kernel) (by decide +kernel) r402)
  · exact Or.inl (branch_weaken a33554432 a8623489024 ((4,0),false) (by decide +kernel) (by decide +kernel) r411)
  · exact Or.inl (branch_weaken a33554432 a34393292800 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34393292800) (by decide +kernel) (transport p5_34012 p4_0123 a2050 a34393292800 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a33554432 a137472507904 ((4,2),false) (by decide +kernel) (by decide +kernel) r412)
  · exact Or.inl (branch_weaken a33554432 a549789368320 ((4,3),false) (by decide +kernel) (by decide +kernel) r407)

def a524288 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false)}

def a524800 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,1),false)}

def a526336 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false)}

def a532480 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,1),false)}

def a557056 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false)}

def a34360262656 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((4,1),false)}

theorem r515 : RobS (insert first (PHP 5 4)) 4 (↑a524288 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a524288 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a524288 a524290 (by decide +kernel) r488)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a524288 a524290 ((0,0),false) (by decide +kernel) (by decide +kernel) r488)
  · exact Or.inl (branch_weaken a524288 a524296 ((0,1),false) (by decide +kernel) (by decide +kernel) r482)
  · exact Or.inl (branch_weaken a524288 a524320 ((0,2),false) (by decide +kernel) (by decide +kernel) r487)
  · exact Or.inl (branch_weaken a524288 a524416 ((0,3),false) (by decide +kernel) (by decide +kernel) r486)
  · exact Or.inl (branch_weaken a524288 a524800 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a524290 a524800 (by decide +kernel) (by decide +kernel) r488))
  · exact Or.inl (branch_weaken a524288 a526336 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a524296 a526336 (by decide +kernel) (by decide +kernel) r482))
  · exact Or.inl (branch_weaken a524288 a532480 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a524320 a532480 (by decide +kernel) (by decide +kernel) r487))
  · exact Or.inl (branch_weaken a524288 a557056 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a524416 a557056 (by decide +kernel) (by decide +kernel) r486))
  · exact Or.inl (branch_weaken a524288 a655360 ((2,0),false) (by decide +kernel) (by decide +kernel) r425)
  · exact Or.inl (branch_weaken a524288 a524288 ((2,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a524288 a2621440 ((2,2),false) (by decide +kernel) (by decide +kernel) r423)
  · exact Or.inl (branch_weaken a524288 a8912896 ((2,3),false) (by decide +kernel) (by decide +kernel) r422)
  · exact Or.inl (branch_weaken a524288 a34078720 ((3,0),false) (by decide +kernel) (by decide +kernel) r417)
  · exact Or.inl (branch_weaken a524288 a134742016 ((3,1),false) (by decide +kernel) (by decide +kernel) r414)
  · exact Or.inl (branch_weaken a524288 a537395200 ((3,2),false) (by decide +kernel) (by decide +kernel) r416)
  · exact Or.inl (branch_weaken a524288 a2148007936 ((3,3),false) (by decide +kernel) (by decide +kernel) r415)
  · exact Or.inl (branch_weaken a524288 a8590458880 ((4,0),false) (by decide +kernel) (by decide +kernel) r447)
  · exact Or.inl (branch_weaken a524288 a34360262656 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34360262656) (by decide +kernel) (transport p5_24013 p4_1023 a514 a34360262656 (by decide +kernel) RUPResearch.KernelBase.r39)))
  · exact Or.inl (branch_weaken a524288 a137439477760 ((4,2),false) (by decide +kernel) (by decide +kernel) r443)
  · exact Or.inl (branch_weaken a524288 a549756338176 ((4,3),false) (by decide +kernel) (by decide +kernel) r442)

def a8388608 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false)}

def a8389120 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,3),false)}

def a8390656 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false)}

def a8396800 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false)}

def a8421376 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false)}

def a34368126976 : Finset (Literal (Fin 5 × Fin 4)) := {((2,3),false),((4,1),false)}

theorem r516 : RobS (insert first (PHP 5 4)) 4 (↑a8388608 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a8388608 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8388608 a8388610 (by decide +kernel) r496)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8388608 a8388610 ((0,0),false) (by decide +kernel) (by decide +kernel) r496)
  · exact Or.inl (branch_weaken a8388608 a8388616 ((0,1),false) (by decide +kernel) (by decide +kernel) r483)
  · exact Or.inl (branch_weaken a8388608 a8388640 ((0,2),false) (by decide +kernel) (by decide +kernel) r492)
  · exact Or.inl (branch_weaken a8388608 a8388736 ((0,3),false) (by decide +kernel) (by decide +kernel) r489)
  · exact Or.inl (branch_weaken a8388608 a8389120 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8388610 a8389120 (by decide +kernel) (by decide +kernel) r496))
  · exact Or.inl (branch_weaken a8388608 a8390656 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8388616 a8390656 (by decide +kernel) (by decide +kernel) r483))
  · exact Or.inl (branch_weaken a8388608 a8396800 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8388640 a8396800 (by decide +kernel) (by decide +kernel) r492))
  · exact Or.inl (branch_weaken a8388608 a8421376 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8388736 a8421376 (by decide +kernel) (by decide +kernel) r489))
  · exact Or.inl (branch_weaken a8388608 a8519680 ((2,0),false) (by decide +kernel) (by decide +kernel) r426)
  · exact Or.inl (branch_weaken a8388608 a8912896 ((2,1),false) (by decide +kernel) (by decide +kernel) r422)
  · exact Or.inl (branch_weaken a8388608 a10485760 ((2,2),false) (by decide +kernel) (by decide +kernel) r424)
  · exact Or.inl (branch_weaken a8388608 a8388608 ((2,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8388608 a41943040 ((3,0),false) (by decide +kernel) (by decide +kernel) r421)
  · exact Or.inl (branch_weaken a8388608 a142606336 ((3,1),false) (by decide +kernel) (by decide +kernel) r418)
  · exact Or.inl (branch_weaken a8388608 a545259520 ((3,2),false) (by decide +kernel) (by decide +kernel) r420)
  · exact Or.inl (branch_weaken a8388608 a2155872256 ((3,3),false) (by decide +kernel) (by decide +kernel) r419)
  · exact Or.inl (branch_weaken a8388608 a8598323200 ((4,0),false) (by decide +kernel) (by decide +kernel) r438)
  · exact Or.inl (branch_weaken a8388608 a34368126976 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34368126976) (by decide +kernel) (transport p5_42013 p4_1302 a2050 a34368126976 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a8388608 a137447342080 ((4,2),false) (by decide +kernel) (by decide +kernel) r437)
  · exact Or.inl (branch_weaken a8388608 a549764202496 ((4,3),false) (by decide +kernel) (by decide +kernel) r436)

def a2097152 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false)}

def a2097664 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false)}

def a2099200 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,2),false)}

def a2105344 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,2),false)}

def a2129920 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,2),false)}

def a34361835520 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((4,1),false)}

theorem r517 : RobS (insert first (PHP 5 4)) 4 (↑a2097152 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a2097152 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2097152 a2097154 (by decide +kernel) r497)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2097152 a2097154 ((0,0),false) (by decide +kernel) (by decide +kernel) r497)
  · exact Or.inl (branch_weaken a2097152 a2097160 ((0,1),false) (by decide +kernel) (by decide +kernel) r484)
  · exact Or.inl (branch_weaken a2097152 a2097184 ((0,2),false) (by decide +kernel) (by decide +kernel) r490)
  · exact Or.inl (branch_weaken a2097152 a2097280 ((0,3),false) (by decide +kernel) (by decide +kernel) r491)
  · exact Or.inl (branch_weaken a2097152 a2097664 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2097154 a2097664 (by decide +kernel) (by decide +kernel) r497))
  · exact Or.inl (branch_weaken a2097152 a2099200 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2097160 a2099200 (by decide +kernel) (by decide +kernel) r484))
  · exact Or.inl (branch_weaken a2097152 a2105344 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2097184 a2105344 (by decide +kernel) (by decide +kernel) r490))
  · exact Or.inl (branch_weaken a2097152 a2129920 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2097280 a2129920 (by decide +kernel) (by decide +kernel) r491))
  · exact Or.inl (branch_weaken a2097152 a2228224 ((2,0),false) (by decide +kernel) (by decide +kernel) r427)
  · exact Or.inl (branch_weaken a2097152 a2621440 ((2,1),false) (by decide +kernel) (by decide +kernel) r423)
  · exact Or.inl (branch_weaken a2097152 a2097152 ((2,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2097152 a10485760 ((2,3),false) (by decide +kernel) (by decide +kernel) r424)
  · exact Or.inl (branch_weaken a2097152 a35651584 ((3,0),false) (by decide +kernel) (by decide +kernel) r434)
  · exact Or.inl (branch_weaken a2097152 a136314880 ((3,1),false) (by decide +kernel) (by decide +kernel) r428)
  · exact Or.inl (branch_weaken a2097152 a538968064 ((3,2),false) (by decide +kernel) (by decide +kernel) r430)
  · exact Or.inl (branch_weaken a2097152 a2149580800 ((3,3),false) (by decide +kernel) (by decide +kernel) r431)
  · exact Or.inl (branch_weaken a2097152 a8592031744 ((4,0),false) (by decide +kernel) (by decide +kernel) r441)
  · exact Or.inl (branch_weaken a2097152 a34361835520 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34361835520) (by decide +kernel) (transport p5_42013 p4_1203 a2050 a34361835520 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a2097152 a137441050624 ((4,2),false) (by decide +kernel) (by decide +kernel) r439)
  · exact Or.inl (branch_weaken a2097152 a549757911040 ((4,3),false) (by decide +kernel) (by decide +kernel) r440)

def a131072 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false)}

def a131584 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,0),false)}

def a133120 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false)}

def a139264 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,0),false)}

def a163840 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,0),false)}

def a34359869440 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((4,1),false)}

theorem r518 : RobS (insert first (PHP 5 4)) 4 (↑a131072 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a131072 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a131072 a131074 (by decide +kernel) r495)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a131072 a131074 ((0,0),false) (by decide +kernel) (by decide +kernel) r495)
  · exact Or.inl (branch_weaken a131072 a131080 ((0,1),false) (by decide +kernel) (by decide +kernel) r485)
  · exact Or.inl (branch_weaken a131072 a131104 ((0,2),false) (by decide +kernel) (by decide +kernel) r494)
  · exact Or.inl (branch_weaken a131072 a131200 ((0,3),false) (by decide +kernel) (by decide +kernel) r493)
  · exact Or.inl (branch_weaken a131072 a131584 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a131074 a131584 (by decide +kernel) (by decide +kernel) r495))
  · exact Or.inl (branch_weaken a131072 a133120 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a131080 a133120 (by decide +kernel) (by decide +kernel) r485))
  · exact Or.inl (branch_weaken a131072 a139264 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a131104 a139264 (by decide +kernel) (by decide +kernel) r494))
  · exact Or.inl (branch_weaken a131072 a163840 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a131200 a163840 (by decide +kernel) (by decide +kernel) r493))
  · exact Or.inl (branch_weaken a131072 a131072 ((2,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a131072 a655360 ((2,1),false) (by decide +kernel) (by decide +kernel) r425)
  · exact Or.inl (branch_weaken a131072 a2228224 ((2,2),false) (by decide +kernel) (by decide +kernel) r427)
  · exact Or.inl (branch_weaken a131072 a8519680 ((2,3),false) (by decide +kernel) (by decide +kernel) r426)
  · exact Or.inl (branch_weaken a131072 a33685504 ((3,0),false) (by decide +kernel) (by decide +kernel) r432)
  · exact Or.inl (branch_weaken a131072 a134348800 ((3,1),false) (by decide +kernel) (by decide +kernel) r429)
  · exact Or.inl (branch_weaken a131072 a537001984 ((3,2),false) (by decide +kernel) (by decide +kernel) r435)
  · exact Or.inl (branch_weaken a131072 a2147614720 ((3,3),false) (by decide +kernel) (by decide +kernel) r433)
  · exact Or.inl (branch_weaken a131072 a8590065664 ((4,0),false) (by decide +kernel) (by decide +kernel) r446)
  · exact Or.inl (branch_weaken a131072 a34359869440 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34359869440) (by decide +kernel) (transport p5_24013 p4_0123 a2050 a34359869440 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a131072 a137439084544 ((4,2),false) (by decide +kernel) (by decide +kernel) r445)
  · exact Or.inl (branch_weaken a131072 a549755944960 ((4,3),false) (by decide +kernel) (by decide +kernel) r444)

def a128 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false)}

def a640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false)}

def a2176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false)}

def a8320 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,2),false)}

def a34359738496 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((4,1),false)}

theorem r519 : RobS (insert first (PHP 5 4)) 4 (↑a128 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a128 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a128 a130 (by decide +kernel) r461)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a128 a130 ((0,0),false) (by decide +kernel) (by decide +kernel) r461)
  · exact Or.inl (branch_weaken a128 a136 ((0,1),false) (by decide +kernel) (by decide +kernel) r459)
  · exact Or.inl (branch_weaken a128 a160 ((0,2),false) (by decide +kernel) (by decide +kernel) r458)
  · exact Or.inl (branch_weaken a128 a128 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a128 a640 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a32770 a640 (by decide +kernel) (by decide +kernel) r501))
  · exact Or.inl (branch_weaken a128 a2176 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a32776 a2176 (by decide +kernel) (by decide +kernel) r500))
  · exact Or.inl (branch_weaken a128 a8320 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a32800 a8320 (by decide +kernel) (by decide +kernel) r499))
  · exact Or.inl (branch_weaken a128 a32896 ((1,3),false) (by decide +kernel) (by decide +kernel) r498)
  · exact Or.inl (branch_weaken a128 a131200 ((2,0),false) (by decide +kernel) (by decide +kernel) r493)
  · exact Or.inl (branch_weaken a128 a524416 ((2,1),false) (by decide +kernel) (by decide +kernel) r486)
  · exact Or.inl (branch_weaken a128 a2097280 ((2,2),false) (by decide +kernel) (by decide +kernel) r491)
  · exact Or.inl (branch_weaken a128 a8388736 ((2,3),false) (by decide +kernel) (by decide +kernel) r489)
  · exact Or.inl (branch_weaken a128 a33554560 ((3,0),false) (by decide +kernel) (by decide +kernel) r454)
  · exact Or.inl (branch_weaken a128 a134217856 ((3,1),false) (by decide +kernel) (by decide +kernel) r452)
  · exact Or.inl (branch_weaken a128 a536871040 ((3,2),false) (by decide +kernel) (by decide +kernel) r453)
  · exact Or.inl (branch_weaken a128 a2147483776 ((3,3),false) (by decide +kernel) (by decide +kernel) r451)
  · exact Or.inl (branch_weaken a128 a8589934720 ((4,0),false) (by decide +kernel) (by decide +kernel) r450)
  · exact Or.inl (branch_weaken a128 a34359738496 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34359738496) (by decide +kernel) (transport p5_40123 p4_1302 a2050 a34359738496 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a128 a137438953600 ((4,2),false) (by decide +kernel) (by decide +kernel) r449)
  · exact Or.inl (branch_weaken a128 a549755814016 ((4,3),false) (by decide +kernel) (by decide +kernel) r448)

def a32 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false)}

def a544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false)}

def a2080 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false)}

def a34359738400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((4,1),false)}

theorem r520 : RobS (insert first (PHP 5 4)) 4 (↑a32 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a32 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a32 a34 (by decide +kernel) r462)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a32 a34 ((0,0),false) (by decide +kernel) (by decide +kernel) r462)
  · exact Or.inl (branch_weaken a32 a40 ((0,1),false) (by decide +kernel) (by decide +kernel) r460)
  · exact Or.inl (branch_weaken a32 a32 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a32 a160 ((0,3),false) (by decide +kernel) (by decide +kernel) r458)
  · exact Or.inl (branch_weaken a32 a544 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8194 a544 (by decide +kernel) (by decide +kernel) r504))
  · exact Or.inl (branch_weaken a32 a2080 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8200 a2080 (by decide +kernel) (by decide +kernel) r503))
  · exact Or.inl (branch_weaken a32 a8224 ((1,2),false) (by decide +kernel) (by decide +kernel) r502)
  · exact Or.inl (branch_weaken a32 a32800 ((1,3),false) (by decide +kernel) (by decide +kernel) r499)
  · exact Or.inl (branch_weaken a32 a131104 ((2,0),false) (by decide +kernel) (by decide +kernel) r494)
  · exact Or.inl (branch_weaken a32 a524320 ((2,1),false) (by decide +kernel) (by decide +kernel) r487)
  · exact Or.inl (branch_weaken a32 a2097184 ((2,2),false) (by decide +kernel) (by decide +kernel) r490)
  · exact Or.inl (branch_weaken a32 a8388640 ((2,3),false) (by decide +kernel) (by decide +kernel) r492)
  · exact Or.inl (branch_weaken a32 a33554464 ((3,0),false) (by decide +kernel) (by decide +kernel) r480)
  · exact Or.inl (branch_weaken a32 a134217760 ((3,1),false) (by decide +kernel) (by decide +kernel) r476)
  · exact Or.inl (branch_weaken a32 a536870944 ((3,2),false) (by decide +kernel) (by decide +kernel) r478)
  · exact Or.inl (branch_weaken a32 a2147483680 ((3,3),false) (by decide +kernel) (by decide +kernel) r470)
  · exact Or.inl (branch_weaken a32 a8589934624 ((4,0),false) (by decide +kernel) (by decide +kernel) r457)
  · exact Or.inl (branch_weaken a32 a34359738400 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34359738400) (by decide +kernel) (transport p5_40123 p4_1203 a2050 a34359738400 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a32 a137438953504 ((4,2),false) (by decide +kernel) (by decide +kernel) r456)
  · exact Or.inl (branch_weaken a32 a549755813920 ((4,3),false) (by decide +kernel) (by decide +kernel) r455)

def a8 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false)}

def a520 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false)}

def a34359738376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((4,1),false)}

theorem r521 : RobS (insert first (PHP 5 4)) 4 (↑a8 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a8 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8 a10 (by decide +kernel) r463)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8 a10 ((0,0),false) (by decide +kernel) (by decide +kernel) r463)
  · exact Or.inl (branch_weaken a8 a8 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8 a40 ((0,2),false) (by decide +kernel) (by decide +kernel) r460)
  · exact Or.inl (branch_weaken a8 a136 ((0,3),false) (by decide +kernel) (by decide +kernel) r459)
  · exact Or.inl (branch_weaken a8 a520 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2050 a520 (by decide +kernel) (by decide +kernel) r506))
  · exact Or.inl (branch_weaken a8 a2056 ((1,1),false) (by decide +kernel) (by decide +kernel) r505)
  · exact Or.inl (branch_weaken a8 a8200 ((1,2),false) (by decide +kernel) (by decide +kernel) r503)
  · exact Or.inl (branch_weaken a8 a32776 ((1,3),false) (by decide +kernel) (by decide +kernel) r500)
  · exact Or.inl (branch_weaken a8 a131080 ((2,0),false) (by decide +kernel) (by decide +kernel) r485)
  · exact Or.inl (branch_weaken a8 a524296 ((2,1),false) (by decide +kernel) (by decide +kernel) r482)
  · exact Or.inl (branch_weaken a8 a2097160 ((2,2),false) (by decide +kernel) (by decide +kernel) r484)
  · exact Or.inl (branch_weaken a8 a8388616 ((2,3),false) (by decide +kernel) (by decide +kernel) r483)
  · exact Or.inl (branch_weaken a8 a33554440 ((3,0),false) (by decide +kernel) (by decide +kernel) r475)
  · exact Or.inl (branch_weaken a8 a134217736 ((3,1),false) (by decide +kernel) (by decide +kernel) r473)
  · exact Or.inl (branch_weaken a8 a536870920 ((3,2),false) (by decide +kernel) (by decide +kernel) r474)
  · exact Or.inl (branch_weaken a8 a2147483656 ((3,3),false) (by decide +kernel) (by decide +kernel) r471)
  · exact Or.inl (branch_weaken a8 a8589934600 ((4,0),false) (by decide +kernel) (by decide +kernel) r469)
  · exact Or.inl (branch_weaken a8 a34359738376 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34359738376) (by decide +kernel) (transport p5_04123 p4_1023 a514 a34359738376 (by decide +kernel) RUPResearch.KernelBase.r39)))
  · exact Or.inl (branch_weaken a8 a137438953480 ((4,2),false) (by decide +kernel) (by decide +kernel) r466)
  · exact Or.inl (branch_weaken a8 a549755813896 ((4,3),false) (by decide +kernel) (by decide +kernel) r464)

def a2 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false)}

def a34359738370 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((4,1),false)}

theorem r522 : RobS (insert first (PHP 5 4)) 4 (↑a2 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 3 (↑a2 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a2 a10 (by decide +kernel) r463)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a2 a2 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a2 a10 ((0,1),false) (by decide +kernel) (by decide +kernel) r463)
  · exact Or.inl (branch_weaken a2 a34 ((0,2),false) (by decide +kernel) (by decide +kernel) r462)
  · exact Or.inl (branch_weaken a2 a130 ((0,3),false) (by decide +kernel) (by decide +kernel) r461)
  · exact Or.inl (branch_weaken a2 a514 ((1,0),false) (by decide +kernel) (by decide +kernel) r507)
  · exact Or.inl (branch_weaken a2 a2050 ((1,1),false) (by decide +kernel) (by decide +kernel) r506)
  · exact Or.inl (branch_weaken a2 a8194 ((1,2),false) (by decide +kernel) (by decide +kernel) r504)
  · exact Or.inl (branch_weaken a2 a32770 ((1,3),false) (by decide +kernel) (by decide +kernel) r501)
  · exact Or.inl (branch_weaken a2 a131074 ((2,0),false) (by decide +kernel) (by decide +kernel) r495)
  · exact Or.inl (branch_weaken a2 a524290 ((2,1),false) (by decide +kernel) (by decide +kernel) r488)
  · exact Or.inl (branch_weaken a2 a2097154 ((2,2),false) (by decide +kernel) (by decide +kernel) r497)
  · exact Or.inl (branch_weaken a2 a8388610 ((2,3),false) (by decide +kernel) (by decide +kernel) r496)
  · exact Or.inl (branch_weaken a2 a33554434 ((3,0),false) (by decide +kernel) (by decide +kernel) r479)
  · exact Or.inl (branch_weaken a2 a134217730 ((3,1),false) (by decide +kernel) (by decide +kernel) r477)
  · exact Or.inl (branch_weaken a2 a536870914 ((3,2),false) (by decide +kernel) (by decide +kernel) r481)
  · exact Or.inl (branch_weaken a2 a2147483650 ((3,3),false) (by decide +kernel) (by decide +kernel) r472)
  · exact Or.inl (branch_weaken a2 a8589934594 ((4,0),false) (by decide +kernel) (by decide +kernel) r468)
  · exact Or.inl (branch_weaken a2 a34359738370 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 3 (↑a34359738370) (by decide +kernel) (transport p5_04123 p4_0123 a2050 a34359738370 (by decide +kernel) RUPResearch.KernelBase.r40)))
  · exact Or.inl (branch_weaken a2 a137438953474 ((4,2),false) (by decide +kernel) (by decide +kernel) r467)
  · exact Or.inl (branch_weaken a2 a549755813890 ((4,3),false) (by decide +kernel) (by decide +kernel) r465)

def a0 : Finset (Literal (Fin 5 × Fin 4)) := ∅

def a512 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false)}

def a2048 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false)}

def a8192 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false)}

def a32768 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false)}

def a34359738368 : Finset (Literal (Fin 5 × Fin 4)) := {((4,1),false)}

theorem r523 : RobS (insert first (PHP 5 4)) 5 (↑a0 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 4 (↑a0 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a0 a2 (by decide +kernel) r522)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a0 a2 ((0,0),false) (by decide +kernel) (by decide +kernel) r522)
  · exact Or.inl (branch_weaken a0 a8 ((0,1),false) (by decide +kernel) (by decide +kernel) r521)
  · exact Or.inl (branch_weaken a0 a32 ((0,2),false) (by decide +kernel) (by decide +kernel) r520)
  · exact Or.inl (branch_weaken a0 a128 ((0,3),false) (by decide +kernel) (by decide +kernel) r519)
  · exact Or.inl (branch_weaken a0 a512 ((1,0),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a2 a512 (by decide +kernel) (by decide +kernel) r522))
  · exact Or.inl (branch_weaken a0 a2048 ((1,1),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8 a2048 (by decide +kernel) (by decide +kernel) r521))
  · exact Or.inl (branch_weaken a0 a8192 ((1,2),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a32 a8192 (by decide +kernel) (by decide +kernel) r520))
  · exact Or.inl (branch_weaken a0 a32768 ((1,3),false) (by decide +kernel) (by decide +kernel) (learned_transport p5_10234 p4_0123 first a128 a32768 (by decide +kernel) (by decide +kernel) r519))
  · exact Or.inl (branch_weaken a0 a131072 ((2,0),false) (by decide +kernel) (by decide +kernel) r518)
  · exact Or.inl (branch_weaken a0 a524288 ((2,1),false) (by decide +kernel) (by decide +kernel) r515)
  · exact Or.inl (branch_weaken a0 a2097152 ((2,2),false) (by decide +kernel) (by decide +kernel) r517)
  · exact Or.inl (branch_weaken a0 a8388608 ((2,3),false) (by decide +kernel) (by decide +kernel) r516)
  · exact Or.inl (branch_weaken a0 a33554432 ((3,0),false) (by decide +kernel) (by decide +kernel) r514)
  · exact Or.inl (branch_weaken a0 a134217728 ((3,1),false) (by decide +kernel) (by decide +kernel) r512)
  · exact Or.inl (branch_weaken a0 a536870912 ((3,2),false) (by decide +kernel) (by decide +kernel) r513)
  · exact Or.inl (branch_weaken a0 a2147483648 ((3,3),false) (by decide +kernel) (by decide +kernel) r511)
  · exact Or.inl (branch_weaken a0 a8589934592 ((4,0),false) (by decide +kernel) (by decide +kernel) r510)
  · exact Or.inl (branch_weaken a0 a34359738368 ((4,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),false)) (by decide +kernel) 4 (↑a34359738368) (by decide +kernel) (transport p5_40123 p4_1023 a2 a34359738368 (by decide +kernel) RUPResearch.KernelBase.r42)))
  · exact Or.inl (branch_weaken a0 a137438953472 ((4,2),false) (by decide +kernel) (by decide +kernel) r509)
  · exact Or.inl (branch_weaken a0 a549755813888 ((4,3),false) (by decide +kernel) (by decide +kernel) r508)

#print axioms r523

end RUPResearch.KernelDominance7
