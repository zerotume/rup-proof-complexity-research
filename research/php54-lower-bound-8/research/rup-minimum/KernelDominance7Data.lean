import KernelCoverageData
import KernelBaseCertified
import ClauseWitness
import KernelPoolExtra3

namespace RUPResearch.KernelDominance7

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def first : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,2),true),((3,3),true),((4,1),false)}

end RUPResearch.KernelDominance7
