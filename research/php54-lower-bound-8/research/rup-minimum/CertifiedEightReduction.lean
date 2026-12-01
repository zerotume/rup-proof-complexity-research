import KernelCoverageCertified
import KernelLearned1Certified
import KernelBaseCertified
import AuditReduction

namespace RUPResearch.EightReduction
open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208
open RUPResearch.CatalogCoverage

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def remainingReps : Finset (Clause (Fin 5 × Fin 4)) := {{((3,3),true),((4,1),false),((4,2),false)},{((3,3),false),((4,1),false),((4,2),false)},{((3,3),false),((4,0),true),((4,1),true),((4,2),true)},{((3,1),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)},{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)},{((2,3),true),((3,2),true),((3,3),true),((4,1),false)},{((2,3),true),((3,2),false),((4,1),false)},{((2,3),false),((3,2),false),((4,1),false)}}
def originals : Finset (Clause (Fin 5 × Fin 4)) := {{((0,0),true),((0,1),true),((0,2),true),((0,3),true)},{((0,0),false),((1,0),false)}}

theorem remaining_card : remainingReps.card = 8 := by decide +kernel

theorem original_member : ∀ C ∈ originals, C ∈ PHP 5 4 := by
  intro C member
  simp only [originals,Finset.mem_insert,Finset.mem_singleton] at member
  rcases member with rfl | rfl
  · exact Or.inl ⟨0,by decide +kernel⟩
  · exact Or.inr ⟨0,1,0,by decide +kernel,by decide +kernel⟩

theorem orbit_roots
    (remaining : ∀ C ∈ remainingReps, RobS (insert C (PHP 5 4)) 5 ∅) :
    ∀ C ∈ OrbitCatalog KernelCoverage.reps, RobS (insert C (PHP 5 4)) 5 ∅ := by
  apply orbit_rob KernelCoverage.reps
  intro C member
  have same : KernelCoverage.reps = insert KernelLearned1.first (remainingReps ∪ originals) := by
    decide +kernel
  rw [same] at member
  rcases Finset.mem_insert.mp member with rfl | rest
  · exact KernelLearned1.php54_rob5_first
  · rcases Finset.mem_union.mp rest with other | original
    · exact remaining C other
    · have hc := original_member C original
      simpa only [Set.insert_eq_of_mem hc] using KernelBase.php54_rob5_base

-- CONDITIONAL: exactly the eight displayed finite representative facts remain.
-- This is not the unconditional numerical lower-bound theorem.
theorem php54_ge8_from_eight_roots
    (remaining : ∀ C ∈ remainingReps, RobS (insert C (PHP 5 4)) 5 ∅) :
    ¬ ∃ ρ : List (Clause (Fin 5 × Fin 4)),
      IsRUPRun (PHP 5 4) ρ ∧ ∅ ∈ ρ ∧ ρ.length ≤ 7 := by
  apply AuditGlue.php54_ge8_conditional (OrbitCatalog KernelCoverage.reps)
    KernelBase.php54_rob5_base KernelCoverage.php54_catalog_cover
  intro C member
  simpa only [Set.union_singleton] using orbit_roots remaining C member

end RUPResearch.EightReduction
#print axioms RUPResearch.EightReduction.php54_ge8_from_eight_roots
