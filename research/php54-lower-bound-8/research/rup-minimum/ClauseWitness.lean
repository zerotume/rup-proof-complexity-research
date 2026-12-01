import LearnedCertificate

namespace RUPResearch.KernelCertificate
open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208
variable {V : Type} [DecidableEq V]

def ClauseWitness (C : Clause V) (U : Finset (Literal V)) (l m : Literal V) : Prop :=
  (l ∈ C ∧ l ∈ U) ∨
  (l ∈ C ∧ m ∈ C ∧ l ≠ m ∧ negLit l ∉ U ∧ negLit m ∉ U)

instance (C : Clause V) (U : Finset (Literal V)) (l m : Literal V) :
    Decidable (ClauseWitness C U l m) := by unfold ClauseWitness; infer_instance

theorem clause_good_witness {C : Clause V} {U : Finset (Literal V)} {l m : Literal V}
    (consistent : Cons (↑U : Set (Literal V))) (witness : ClauseWitness C U l m) :
    ClauseGood C U := by
  rcases witness with ⟨hl,hu⟩ | ⟨hl,hm,ne,hn,hnm⟩
  · refine ⟨?_,⟨l,hl,consistent l hu⟩⟩
    intro r _ forced
    by_cases same : l = r
    · simpa [same] using hu
    · exact False.elim (consistent l hu (forced l hl same))
  · refine ⟨?_,⟨l,hl,hn⟩⟩
    intro r _ forced
    by_cases same : l = r
    · exact False.elim (hnm (forced m hm (by simpa [same] using ne.symm)))
    · exact False.elim (hn (forced l hl same))

theorem good_php_insert_witness {m n : ℕ} {C : Clause (Fin m × Fin n)}
    {U : Finset (Literal (Fin m × Fin n))} (l r : Literal (Fin m × Fin n))
    (base : Good (phpList m n) U) (witness : ClauseWitness C U l r) :
    RobS (insert C (PHP m n)) 0 (↑U : Set (Literal (Fin m × Fin n))) :=
  good_php_insert_small base (clause_good_witness base.2.2 witness)

end RUPResearch.KernelCertificate
#print axioms RUPResearch.KernelCertificate.good_php_insert_witness
