import KernelBaseData

namespace RUPResearch.KernelBase

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

theorem good0 : Good (phpList 5 4) u0 := by decide +kernel

theorem good2 : Good (phpList 5 4) u2 := by decide +kernel

theorem good10 : Good (phpList 5 4) u10 := by decide +kernel

theorem good514 : Good (phpList 5 4) u514 := by decide +kernel

theorem good522 : Good (phpList 5 4) u522 := by decide +kernel

theorem good2050 : Good (phpList 5 4) u2050 := by decide +kernel

theorem good2570 : Good (phpList 5 4) u2570 := by decide +kernel

theorem good8202 : Good (phpList 5 4) u8202 := by decide +kernel

end RUPResearch.KernelBase
