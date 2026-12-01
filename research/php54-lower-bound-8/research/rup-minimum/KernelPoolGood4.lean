import KernelPoolGood3

namespace RUPResearch.KernelPool

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def u560529418250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)}

theorem good560529418250 : Good (phpList 5 4) u560529418250 := by decide +kernel

def u586299220490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,1),false),((4,3),false)}

theorem good586299220490 : Good (phpList 5 4) u586299220490 := by decide +kernel

#print axioms good586299220490

end RUPResearch.KernelPool
