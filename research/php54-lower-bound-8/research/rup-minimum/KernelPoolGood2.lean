import KernelPoolGood1

namespace RUPResearch.KernelPool

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def u43118103050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)}

theorem good43118103050 : Good (phpList 5 4) u43118103050 := by decide +kernel

def u146197318154 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,2),false)}

theorem good146197318154 : Good (phpList 5 4) u146197318154 := by decide +kernel

def u559019468840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)}

theorem good559019468840 : Good (phpList 5 4) u559019468840 := by decide +kernel

def u146599971338 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

theorem good146599971338 : Good (phpList 5 4) u146599971338 := by decide +kernel

def u558916831754 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)}

theorem good558916831754 : Good (phpList 5 4) u558916831754 := by decide +kernel

def u172369775114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,1),false),((4,2),false)}

theorem good172369775114 : Good (phpList 5 4) u172369775114 := by decide +kernel

def u559017495050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)}

theorem good559017495050 : Good (phpList 5 4) u559017495050 := by decide +kernel

def u559019468810 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)}

theorem good559019468810 : Good (phpList 5 4) u559019468810 := by decide +kernel

#print axioms good559019468810

end RUPResearch.KernelPool
