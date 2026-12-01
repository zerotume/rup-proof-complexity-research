import KernelPoolExtra1

namespace RUPResearch.KernelPool

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def u37052514432 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,3),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

theorem good37052514432 : Good (phpList 5 4) u37052514432 := by decide +kernel

#print axioms good37052514432

def u37052489760 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

theorem good37052489760 : Good (phpList 5 4) u37052489760 := by decide +kernel

#print axioms good37052489760

def u586808295552 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

theorem good586808295552 : Good (phpList 5 4) u586808295552 := by decide +kernel

#print axioms good586808295552

def u45642940416 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

theorem good45642940416 : Good (phpList 5 4) u45642940416 := by decide +kernel

#print axioms good45642940416

def u174491959296 : Finset (Literal (Fin 5 × Fin 4)) := {((2,1),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

theorem good174491959296 : Good (phpList 5 4) u174491959296 := by decide +kernel

#print axioms good174491959296

def u45642416136 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,3),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

theorem good45642416136 : Good (phpList 5 4) u45642416136 := by decide +kernel

#print axioms good45642416136

def u586808426496 : Finset (Literal (Fin 5 × Fin 4)) := {((2,0),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,3),false)}

theorem good586808426496 : Good (phpList 5 4) u586808426496 := by decide +kernel

#print axioms good586808426496

def u37052483586 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

theorem good37052483586 : Good (phpList 5 4) u37052483586 := by decide +kernel

#print axioms good37052483586

end RUPResearch.KernelPool
