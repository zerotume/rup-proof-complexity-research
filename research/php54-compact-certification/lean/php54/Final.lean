import PHPBase
import PHPCatMain
import CovMain
import AuditReduction

namespace PEqualNP.Outside.L_pcx_726

open PEqualNP.ProofComplexity PEqualNP.Search

section FinalGlue

theorem robS_iff {W : Type} (G : Set (Clause W)) :
    ∀ (k : ℕ) (S : Set (Literal W)), RobS G k S ↔ L_meta_9208.RobS G k S
  | 0, _ => Iff.rfl
  | k + 1, S => by
    simp only [RobS, L_meta_9208.RobS, robS_iff G k]

theorem rob_bridge {G : Set (Clause (Fin 5 × Fin 4))} (h : RobS G 5 ∅) :
    L_meta_9208.RobS G 5 ∅ :=
  (robS_iff G 5 ∅).mp h

def originals : Finset (Clause (Fin 5 × Fin 4)) := {{((0,0),true),((0,1),true),((0,2),true),((0,3),true)},{((0,0),false),((1,0),false)}}

theorem original_member : ∀ C ∈ originals, C ∈ PHP 5 4 := by
  intro C member
  simp only [originals,Finset.mem_insert,Finset.mem_singleton] at member
  rcases member with rfl | rfl
  · exact Or.inl ⟨0,by decide +kernel⟩
  · exact Or.inr ⟨0,1,0,by decide +kernel,by decide +kernel⟩
theorem reps_split : reps = insert learnedFirst (remainingReps ∪ originals) := by
  decide +kernel

theorem reps_certs : ∀ M ∈ reps, L_meta_9208.RobS (insert M (PHP 5 4)) 5 ∅ := by
  intro M hM
  rw [reps_split] at hM
  rcases Finset.mem_insert.mp hM with rfl | rest
  · exact rob_bridge learned_first_compact
  · rcases Finset.mem_union.mp rest with h | h
    · exact rob_bridge (remaining_roots_compact M h)
    · rw [Set.insert_eq_of_mem (original_member M h)]
      exact rob_bridge php54_rob5_base_compact

theorem orbit_roots_compact : ∀ C ∈ RUPResearch.CatalogCoverage.OrbitCatalog reps,
    L_meta_9208.RobS (insert C (PHP 5 4)) 5 ∅ :=
  RUPResearch.CatalogCoverage.orbit_rob reps reps_certs

theorem php54_ge8_compact : ¬ ∃ ρ : List (Clause (Fin 5 × Fin 4)),
    IsRUPRun (PHP 5 4) ρ ∧ ∅ ∈ ρ ∧ ρ.length ≤ 7 := by
  apply AuditGlue.php54_ge8_conditional (RUPResearch.CatalogCoverage.OrbitCatalog reps)
    (rob_bridge php54_rob5_base_compact) php54_catalog_cover_compact
  intro C member
  simpa only [Set.union_singleton] using orbit_roots_compact C member

end FinalGlue

end PEqualNP.Outside.L_pcx_726

theorem PEqualNP.Outside.L_pcx_726 : ¬ (∃ ρ : List (PEqualNP.ProofComplexity.Clause (Fin (4 + 1) × Fin 4)), PEqualNP.Search.IsRUPRun (PEqualNP.ProofComplexity.PHP (4 + 1) 4) ρ ∧ (∅ : PEqualNP.ProofComplexity.Clause (Fin (4 + 1) × Fin 4)) ∈ ρ ∧ ρ.length ≤ 7) := by
  exact PEqualNP.Outside.L_pcx_726.php54_ge8_compact
