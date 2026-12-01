import StableReuse
import BranchOnly

namespace RUPResearch.KernelCertificate
open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208
variable {V : Type} [DecidableEq V]

def ClauseGood (C : Clause V) (U : Finset (Literal V)) : Prop :=
  (∀ l ∈ C, (∀ m ∈ C, m ≠ l → negLit m ∈ U) → l ∈ U) ∧
  (∃ l ∈ C, negLit l ∉ U)

instance (C : Clause V) (U : Finset (Literal V)) : Decidable (ClauseGood C U) := by
  unfold ClauseGood
  infer_instance

theorem good_php_insert_small {m n : ℕ} {C : Clause (Fin m × Fin n)}
    {U : Finset (Literal (Fin m × Fin n))}
    (base : Good (phpList m n) U) (extra : ClauseGood C U) :
    RobS (insert C (PHP m n)) 0 (↑U : Set (Literal (Fin m × Fin n))) := by
  apply good_php_insert base
  refine ⟨?_, ?_, base.2.2⟩
  · intro D hd
    have same : D = C := List.mem_singleton.mp hd
    simpa only [same] using extra.1
  · intro D hd
    have same : D = C := List.mem_singleton.mp hd
    simpa only [same] using extra.2

theorem learned_transport {m n k : ℕ} (ep : Equiv.Perm (Fin m)) (eh : Equiv.Perm (Fin n))
    (C : Clause (Fin m × Fin n)) (U T : Finset (Literal (Fin m × Fin n)))
    (fixed : Renaming.clause (Equiv.prodCongr ep eh) C = C)
    (mapped : Renaming.clause (Equiv.prodCongr ep eh) U = T)
    (proof : RobS (insert C (PHP m n)) k (↑U : Set (Literal (Fin m × Fin n)))) :
    RobS (insert C (PHP m n)) k (↑T : Set (Literal (Fin m × Fin n))) := by
  have result := Renaming.rob_php_insert ep eh proof
  rwa [fixed,assumptions_finset,mapped] at result

theorem cube_mono {G : Set (Clause V)} {k : ℕ} (U T : Finset (Literal V))
    (includes : U ⊆ T) (proof : RobS G k (↑T : Set (Literal V))) :
    RobS G k (↑U : Set (Literal V)) :=
  rob_assumptions_mono (fun _ h => includes h) k proof

end RUPResearch.KernelCertificate
#print axioms RUPResearch.KernelCertificate.good_php_insert_small
#print axioms RUPResearch.KernelCertificate.learned_transport
