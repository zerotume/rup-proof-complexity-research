import CovMain
import PHPCatMain

/-! Step 3 audit (independent study, Claude): statement form, consistency of the
coverage catalog with the Step 2 robustness facts, and axioms. -/

namespace PEqualNP.Outside.L_pcx_726

open PEqualNP.ProofComplexity PEqualNP.Search

/-- The coverage theorem has exactly the released statement form. -/
example : ∀ C, IsRUP (PHP 5 4) C → (¬ ∃ l ∈ C, negLit l ∈ C) →
    ∃ M ∈ RUPResearch.CatalogCoverage.OrbitCatalog reps, M ⊆ C :=
  php54_catalog_cover_compact

/-- Verbatim copy of the release definition (CertifiedEightReduction). -/
def originals : Finset (Clause (Fin 5 × Fin 4)) := {{((0,0),true),((0,1),true),((0,2),true),((0,3),true)},{((0,0),false),((1,0),false)}}

/-- Same decomposition the release proves for its own `reps` (orbit_roots). -/
theorem reps_split : reps = insert learnedFirst (remainingReps ∪ originals) := by decide +kernel

#print axioms php54_catalog_cover_compact
#print axioms reps_split
#print axioms seg_sound
#print axioms chk_sound
#print axioms cov_root
#print axioms cov_catalog
#print axioms ok54
#print axioms sem_sub
#print axioms not_rup_of_rob0
#print axioms denP_swap
#print axioms pm_iv
#print axioms covT10

end PEqualNP.Outside.L_pcx_726
