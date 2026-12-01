import CertifiedEightReduction
import KernelDominance2Certified
import KernelDominance3Certified
import KernelDominance4Certified
import KernelDominance5Certified
import KernelDominance6Certified
import KernelDominance7Certified
import KernelDominance8Certified
import KernelDominance9Certified

namespace RUPResearch.CertifiedBounds
open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

-- Every finite premise of the independently supplied reduction is discharged
-- by an ordinary kernel-checked theorem. No Python result is an assumption.
theorem remaining_roots : ∀ C ∈ EightReduction.remainingReps,
    RobS (insert C (PHP 5 4)) 5 ∅ := by
  intro C member
  simp only [EightReduction.remainingReps, Finset.mem_insert,
    Finset.mem_singleton] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact KernelDominance2.php54_rob5_first
  · exact KernelDominance3.php54_rob5_first
  · exact KernelDominance4.php54_rob5_first
  · exact KernelDominance5.php54_rob5_first
  · exact KernelDominance6.php54_rob5_first
  · exact KernelDominance7.php54_rob5_first
  · exact KernelDominance8.php54_rob5_first
  · exact KernelDominance9.php54_rob5_first

theorem php54_ge8 :
    ¬ ∃ ρ : List (Clause (Fin 5 × Fin 4)),
      IsRUPRun (PHP 5 4) ρ ∧ ∅ ∈ ρ ∧ ρ.length ≤ 7 :=
  EightReduction.php54_ge8_from_eight_roots remaining_roots

theorem php54_length_ge8 (ρ : List (Clause (Fin 5 × Fin 4)))
    (legal : IsRUPRun (PHP 5 4) ρ) (refutes : ∅ ∈ ρ) : 8 ≤ ρ.length := by
  by_contra too_short
  exact php54_ge8 ⟨ρ, legal, refutes, by omega⟩

end RUPResearch.CertifiedBounds
#print RUPResearch.CertifiedBounds.php54_ge8
#print axioms RUPResearch.CertifiedBounds.php54_ge8
#print axioms RUPResearch.CertifiedBounds.php54_length_ge8
