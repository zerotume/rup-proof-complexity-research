import KernelCoverageNode42

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

theorem php54_catalog_cover : ∀ C, IsRUP (PHP 5 4) C →
    (¬ ∃ l ∈ C, negLit l ∈ C) → ∃ M ∈ OrbitCatalog reps, M ⊆ C := by
  apply semantic_catalog_cover
  intro C region normal minimal
  apply n5377 C ?_ normal minimal
  exact region_remaining (by rw [Finset.toList_toFinset]; decide +kernel : (Finset.univ.toList : List (Fin 5 × Fin 4)).toFinset = t5377.toFinset) region

#print axioms php54_catalog_cover

end RUPResearch.KernelCoverage
