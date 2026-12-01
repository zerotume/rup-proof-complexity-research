import SourceRobustness

-- This fragment follows SourceRobustness.lean in generated standalone pilots.
namespace RUPResearch.KernelCertificate
open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

variable {V : Type} [DecidableEq V]

def Good (G : List (Clause V)) (U : Finset (Literal V)) : Prop :=
  (∀ D ∈ G, ∀ l ∈ D, (∀ m ∈ D, m ≠ l → negLit m ∈ U) → l ∈ U) ∧
  (∀ D ∈ G, ∃ l ∈ D, negLit l ∉ U) ∧
  (∀ l ∈ U, negLit l ∉ U)

instance (G : List (Clause V)) (U : Finset (Literal V)) : Decidable (Good G U) := by
  unfold Good
  infer_instance

theorem good_rob0 {G : List (Clause V)} {U : Finset (Literal V)}
    (good : Good G U) : RobS {D | D ∈ G} 0 (↑U : Set (Literal V)) := by
  exact ⟨↑U, Set.Subset.refl _, good.1, good.2.1, good.2.2⟩

def phpList (m n : ℕ) : List (Clause (Fin m × Fin n)) :=
  List.ofFn (fun i : Fin m => Finset.univ.image (fun j : Fin n => ((i,j),true))) ++
  (List.ofFn (fun i : Fin m =>
    (List.ofFn (fun r : Fin m =>
      (List.ofFn (fun j : Fin n =>
        if i ≠ r then [{((i,j),false),((r,j),false)}] else [])).flatten)).flatten)).flatten

theorem phpList_formula (m n : ℕ) : {D | D ∈ phpList m n} = PHP m n := by
  ext D
  simp [phpList, PHP, eq_comm]

theorem good_php {m n : ℕ} {U : Finset (Literal (Fin m × Fin n))}
    (good : Good (phpList m n) U) : RobS (PHP m n) 0 (↑U : Set (Literal (Fin m × Fin n))) := by
  simpa only [phpList_formula] using good_rob0 good

theorem assumptions_finset {Z : Type} (e : V ≃ Z) (U : Finset (Literal V)) :
    Renaming.assumptions e (↑U : Set (Literal V)) = ↑(Renaming.clause e U) := by
  ext l
  simp [Renaming.assumptions, Renaming.clause]

theorem transport {m n k : ℕ} (ep : Equiv.Perm (Fin m)) (eh : Equiv.Perm (Fin n))
    (U T : Finset (Literal (Fin m × Fin n)))
    (mapped : Renaming.clause (Equiv.prodCongr ep eh) U = T)
    (proof : RobS (PHP m n) k (↑U : Set (Literal (Fin m × Fin n)))) :
    RobS (PHP m n) k (↑T : Set (Literal (Fin m × Fin n))) := by
  have result := Renaming.rob_php ep eh proof
  rwa [assumptions_finset, mapped] at result

theorem rob_succ_vars {G : Set (Clause V)} {k : ℕ} {A : Set (Literal V)}
    (previous : RobS G k A)
    (branches : ∀ v : V, RobS G k (A ∪ {(v,false)}) ∨ RobS G k (A ∪ {(v,true)})) :
    RobS G (k+1) A := by
  refine ⟨previous, ?_⟩
  rintro ⟨v,b⟩
  cases b
  · simpa [negLit] using (branches v).symm
  · simpa [negLit] using branches v

theorem branch_weaken {G : Set (Clause V)} {k : ℕ}
    (U T : Finset (Literal V)) (l : Literal V)
    (includes : U ⊆ T) (chosen : l ∈ T)
    (proof : RobS G k (↑T : Set (Literal V))) :
    RobS G k ((↑U : Set (Literal V)) ∪ {l}) := by
  apply rob_assumptions_mono _ k proof
  rintro m (old | added)
  · exact includes old
  · exact Set.mem_singleton_iff.mp added ▸ chosen

end RUPResearch.KernelCertificate

#print axioms RUPResearch.KernelCertificate.good_rob0
#print axioms RUPResearch.KernelCertificate.transport
#print axioms RUPResearch.KernelCertificate.rob_succ_vars
