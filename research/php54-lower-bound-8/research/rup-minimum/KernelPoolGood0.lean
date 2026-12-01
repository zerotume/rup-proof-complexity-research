import StableReuse
import KernelBaseGood0
import KernelBaseGood1
import KernelBaseGood2
import KernelBaseGood3
import KernelBaseGood4
import KernelBaseGood5

namespace RUPResearch.KernelPool

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def u655521488928 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((2,2),false),((3,2),false),((3,3),false),((4,1),false),((4,2),true),((4,3),false)}

theorem good655521488928 : Good (phpList 5 4) u655521488928 := by decide +kernel

def u561055433322 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),true),((3,2),false),((3,3),false),((4,0),false),((4,3),false)}

theorem good561055433322 : Good (phpList 5 4) u561055433322 := by decide +kernel

def u34494481930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),true),((2,1),false),((3,1),false),((4,1),false)}

theorem good34494481930 : Good (phpList 5 4) u34494481930 := by decide +kernel

def u34494613002 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),true),((2,0),false),((2,1),false),((3,1),false),((4,1),false)}

theorem good34494613002 : Good (phpList 5 4) u34494613002 := by decide +kernel

def u34496579082 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((1,0),false),((1,1),true),((2,1),false),((2,2),false),((3,1),false),((4,1),false)}

theorem good34496579082 : Good (phpList 5 4) u34496579082 := by decide +kernel

def u146599445033 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),true),((0,1),false),((0,2),false),((1,0),false),((2,0),false),((3,0),false),((3,2),false),((4,0),false),((4,2),false)}

theorem good146599445033 : Good (phpList 5 4) u146599445033 := by decide +kernel

def u137977929754 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),true),((1,2),false),((2,2),false),((3,2),false),((4,2),false)}

theorem good137977929754 : Good (phpList 5 4) u137977929754 := by decide +kernel

def u621170172010 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,2),false),((3,3),false),((4,2),true),((4,3),false)}

theorem good621170172010 : Good (phpList 5 4) u621170172010 := by decide +kernel

#print axioms good621170172010

end RUPResearch.KernelPool
