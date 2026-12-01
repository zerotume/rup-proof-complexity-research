import KernelCoverageData
import KernelBaseCertified
import ClauseWitness

namespace RUPResearch.KernelDominance4

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def first : Clause (Fin 5 × Fin 4) := {((3,3),false),((4,0),true),((4,1),true),((4,2),true)}

end RUPResearch.KernelDominance4
