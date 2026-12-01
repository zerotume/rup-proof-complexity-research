import CoverageSemantics

namespace RUPResearch.CatalogCoverage
open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

variable {V W Z : Type} [DecidableEq V] [DecidableEq W] [DecidableEq Z]

theorem clause_trans (e : V ≃ W) (f : W ≃ Z) (C : Clause V) :
    Renaming.clause f (Renaming.clause e C) = Renaming.clause (e.trans f) C := by
  simp only [Renaming.clause, Finset.map_map]
  congr 1

def OrbitCatalog {m n : ℕ} (reps : Finset (Clause (Fin m × Fin n))) :
    Set (Clause (Fin m × Fin n)) :=
  {C | ∃ M ∈ reps, ∃ ep : Equiv.Perm (Fin m), ∃ eh : Equiv.Perm (Fin n),
    C = Renaming.clause (Equiv.prodCongr ep eh) M}

theorem orbit_map {m n : ℕ} (reps : Finset (Clause (Fin m × Fin n)))
    (ep : Equiv.Perm (Fin m)) (eh : Equiv.Perm (Fin n)) {C : Clause (Fin m × Fin n)}
    (member : C ∈ OrbitCatalog reps) :
    Renaming.clause (Equiv.prodCongr ep eh) C ∈ OrbitCatalog reps := by
  obtain ⟨M,hm,rp,rh,rfl⟩ := member
  refine ⟨M,hm,rp.trans ep,rh.trans eh,?_⟩
  exact clause_trans (Equiv.prodCongr rp rh) (Equiv.prodCongr ep eh) M

theorem orbit_rob {m n k : ℕ} (reps : Finset (Clause (Fin m × Fin n)))
    (certs : ∀ M ∈ reps, RobS (insert M (PHP m n)) k ∅) :
    ∀ C ∈ OrbitCatalog reps, RobS (insert C (PHP m n)) k ∅ := by
  rintro C ⟨M,hm,ep,eh,rfl⟩
  simpa [Renaming.assumptions] using Renaming.rob_php_insert ep eh (certs M hm)

theorem sem_subhit {G Cat : Set (Clause V)} {remaining : List V} {A M : Clause V}
    (member : M ∈ Cat) (subset : M ⊆ A) : Sem G Cat remaining A := by
  intro C region _ _
  exact ⟨M,member,subset.trans region.1⟩

theorem sem_grid_rename {m n : ℕ} (reps : Finset (Clause (Fin m × Fin n)))
    (ep : Equiv.Perm (Fin m)) (eh : Equiv.Perm (Fin n))
    {A B : Clause (Fin m × Fin n)} {R T : List (Fin m × Fin n)}
    (mapped_A : Renaming.clause (Equiv.prodCongr ep eh) A = B)
    (mapped_R : (R.map (Equiv.prodCongr ep eh)).toFinset = T.toFinset)
    (child : Sem (PHP m n) (OrbitCatalog reps) T B) :
    Sem (PHP m n) (OrbitCatalog reps) R A := by
  apply sem_rename (Equiv.prodCongr ep eh) (Renaming.formula_php ep eh)
    (fun M hm => orbit_map reps ep.symm eh.symm hm) mapped_A mapped_R child

end RUPResearch.CatalogCoverage

#print axioms RUPResearch.CatalogCoverage.orbit_rob
#print axioms RUPResearch.CatalogCoverage.sem_grid_rename
