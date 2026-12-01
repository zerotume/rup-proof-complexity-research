import KernelCoverageData
import KernelBaseCertified
import ClauseWitness

namespace RUPResearch.KernelDominance2

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def first : Clause (Fin 5 × Fin 4) := {((3,3),true),((4,1),false),((4,2),false)}

end RUPResearch.KernelDominance2
