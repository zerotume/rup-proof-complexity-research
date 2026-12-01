import KernelPoolExtra0

namespace RUPResearch.KernelPool

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def u174491437056 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false),((4,2),false)}

theorem good174491437056 : Good (phpList 5 4) u174491437056 := by decide +kernel

#print axioms good174491437056

def u37054578720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

theorem good37054578720 : Good (phpList 5 4) u37054578720 := by decide +kernel

#print axioms good37054578720

def u37053007872 : Finset (Literal (Fin 5 × Fin 4)) := {((1,1),false),((2,1),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

theorem good37053007872 : Good (phpList 5 4) u37053007872 := by decide +kernel

#print axioms good37053007872

def u45642424320 : Finset (Literal (Fin 5 × Fin 4)) := {((1,2),false),((2,3),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)}

theorem good45642424320 : Good (phpList 5 4) u45642424320 := by decide +kernel

#print axioms good45642424320

def u37052612640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

theorem good37052612640 : Good (phpList 5 4) u37052612640 := by decide +kernel

#print axioms good37052612640

def u37052489730 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

theorem good37052489730 : Good (phpList 5 4) u37052489730 := by decide +kernel

#print axioms good37052489730

def u37052482176 : Finset (Literal (Fin 5 × Fin 4)) := {((0,3),false),((1,0),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

theorem good37052482176 : Good (phpList 5 4) u37052482176 := by decide +kernel

#print axioms good37052482176

def u37052489736 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((2,3),false),((3,2),false),((3,3),false),((4,1),false)}

theorem good37052489736 : Good (phpList 5 4) u37052489736 := by decide +kernel

#print axioms good37052489736

end RUPResearch.KernelPool
