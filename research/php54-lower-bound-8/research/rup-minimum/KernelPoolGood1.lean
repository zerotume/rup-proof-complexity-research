import KernelPoolGood0

namespace RUPResearch.KernelPool

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def u689883349120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),true),((3,2),false),((3,3),false),((4,2),false),((4,3),false)}

theorem good689883349120 : Good (phpList 5 4) u689883349120 := by decide +kernel

def u174392877090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,1),false),((4,2),false)}

theorem good174392877090 : Good (phpList 5 4) u174392877090 := by decide +kernel

def u174392877216 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,1),false),((4,2),false)}

theorem good174392877216 : Good (phpList 5 4) u174392877216 := by decide +kernel

def u708838033930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),true),((4,1),true),((4,2),false),((4,3),false)}

theorem good708838033930 : Good (phpList 5 4) u708838033930 := by decide +kernel

def u726017903114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem good726017903114 : Good (phpList 5 4) u726017903114 := by decide +kernel

def u726420556298 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem good726420556298 : Good (phpList 5 4) u726420556298 := by decide +kernel

def u726422129162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)}

theorem good726422129162 : Good (phpList 5 4) u726422129162 := by decide +kernel

def u561183328778 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

theorem good561183328778 : Good (phpList 5 4) u561183328778 := by decide +kernel

#print axioms good561183328778

end RUPResearch.KernelPool
