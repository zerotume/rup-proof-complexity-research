import KernelPoolGood2

namespace RUPResearch.KernelPool

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def u560529418280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

theorem good560529418280 : Good (phpList 5 4) u560529418280 := by decide +kernel

def u558918404618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)}

theorem good558918404618 : Good (phpList 5 4) u558918404618 := by decide +kernel

def u172371347978 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,1),false),((4,2),false)}

theorem good172371347978 : Good (phpList 5 4) u172371347978 := by decide +kernel

def u559019461130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)}

theorem good559019461130 : Good (phpList 5 4) u559019461130 := by decide +kernel

def u559019067914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)}

theorem good559019067914 : Good (phpList 5 4) u559019067914 := by decide +kernel

def u560529416714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

theorem good560529416714 : Good (phpList 5 4) u560529416714 := by decide +kernel

def u559019467274 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)}

theorem good559019467274 : Good (phpList 5 4) u559019467274 := by decide +kernel

def u586299220514 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,1),false),((4,3),false)}

theorem good586299220514 : Good (phpList 5 4) u586299220514 := by decide +kernel

#print axioms good586299220514

end RUPResearch.KernelPool
