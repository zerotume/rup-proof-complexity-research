import KernelPoolGood4

namespace RUPResearch.KernelPool

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def u37054579200 : Finset (Literal (Fin 5 × Fin 4)) := {((1,0),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

theorem good37054579200 : Good (phpList 5 4) u37054579200 := by decide +kernel

#print axioms good37054579200

def u37052612736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,0),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

theorem good37052612736 : Good (phpList 5 4) u37052612736 := by decide +kernel

#print axioms good37052612736

def u45642448896 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,3),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

theorem good45642448896 : Good (phpList 5 4) u45642448896 := by decide +kernel

#print axioms good45642448896

def u45644513280 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

theorem good45644513280 : Good (phpList 5 4) u45644513280 := by decide +kernel

#print axioms good45644513280

def u174493532160 : Finset (Literal (Fin 5 × Fin 4)) := {((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

theorem good174493532160 : Good (phpList 5 4) u174493532160 := by decide +kernel

#print axioms good174493532160

def u37054578696 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

theorem good37054578696 : Good (phpList 5 4) u37054578696 := by decide +kernel

#print axioms good37054578696

def u37052483712 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,1),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

theorem good37052483712 : Good (phpList 5 4) u37052483712 := by decide +kernel

#print axioms good37052483712

def u37053038592 : Finset (Literal (Fin 5 × Fin 4)) := {((1,3),false),((2,1),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

theorem good37053038592 : Good (phpList 5 4) u37053038592 := by decide +kernel

#print axioms good37053038592

end RUPResearch.KernelPool
