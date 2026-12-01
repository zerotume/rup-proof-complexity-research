import KernelPoolExtra2

namespace RUPResearch.KernelPool

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def u37052483592 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

theorem good37052483592 : Good (phpList 5 4) u37052483592 := by decide +kernel

#print axioms good37052483592

def u37052614656 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,0),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

theorem good37052614656 : Good (phpList 5 4) u37052614656 := by decide +kernel

#print axioms good37052614656

end RUPResearch.KernelPool
