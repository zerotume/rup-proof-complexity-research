import CatalogRenaming

namespace RUPResearch.CatalogCoverage
open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208
variable {V : Type} [DecidableEq V]

-- Semantic nodes permit DAG sharing and explicit symmetry witnesses. A
-- concrete certificate still must prove every leaf and every child mapping.
def Sem (G Cat : Set (Clause V)) (remaining : List V) (A : Clause V) : Prop :=
  ∀ C, Region A remaining C → (¬ ∃ l ∈ C, negLit l ∈ C) →
    Minimal G C → ∃ M ∈ Cat, M ⊆ C

theorem sem_hit {G Cat : Set (Clause V)} {remaining : List V} {A : Clause V}
    (member : A ∈ Cat) : Sem G Cat remaining A := by
  intro C region _ _
  exact ⟨A,member,region.1⟩

theorem sem_redundant {G Cat : Set (Clause V)} {remaining : List V} {A : Clause V}
    {l : Literal V} (member : l ∈ A)
    (forced : UPForces G (negLit '' (↑(A.erase l) : Set (Literal V))) (negLit l)) :
    Sem G Cat remaining A := by
  intro C region _ minimal
  exact False.elim (prefix_independent minimal region.1 member forced)

theorem sem_leaf {G Cat : Set (Clause V)} {A : Clause V} (safe : ¬ IsRUP G A) :
    Sem G Cat [] A := by
  intro C region normalized minimal
  exact cover_minimal (Cover.leaf safe) region normalized minimal

theorem sem_split {G Cat : Set (Clause V)} {remaining : List V} {A : Clause V} {v : V}
    (skip : Sem G Cat remaining A)
    (negative : Sem G Cat remaining (insert (v,false) A))
    (positive : Sem G Cat remaining (insert (v,true) A)) : Sem G Cat (v::remaining) A := by
  intro C region normalized minimal
  by_cases hn : (v,false) ∈ C
  · exact negative C (region_select region normalized hn) normalized minimal
  · by_cases hp : (v,true) ∈ C
    · exact positive C (region_select region normalized hp) normalized minimal
    · exact skip C (region_skip region hn hp) normalized minimal

theorem region_rename (e : Equiv.Perm V) {A C : Clause V} {remaining : List V}
    (region : Region A remaining C) :
    Region (Renaming.clause e A) (remaining.map e) (Renaming.clause e C) := by
  refine ⟨Finset.map_subset_map.mpr region.1, ?_⟩
  intro l member
  obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp member
  rcases region.2 k hk with old | allowed
  · exact Or.inl ((Renaming.mem_clause e A k).2 old)
  · exact Or.inr (List.mem_map.mpr ⟨k.1,allowed,rfl⟩)

theorem region_remaining {A C : Clause V} {R T : List V}
    (same : R.toFinset = T.toFinset) (region : Region A R C) : Region A T C := by
  refine ⟨region.1, fun l member => ?_⟩
  rcases region.2 l member with old | allowed
  · exact Or.inl old
  · right
    have : l.1 ∈ R.toFinset := by simpa using allowed
    rw [same] at this
    simpa using this

theorem sem_rename {G Cat : Set (Clause V)} (e : Equiv.Perm V)
    (base : Renaming.formula e G = G)
    (catalog_back : ∀ M ∈ Cat, Renaming.clause e.symm M ∈ Cat)
    {A B : Clause V} {R T : List V}
    (mapped_A : Renaming.clause e A = B)
    (mapped_R : (R.map e).toFinset = T.toFinset)
    (child : Sem G Cat T B) : Sem G Cat R A := by
  intro C region normalized minimal
  have new_region := region_remaining mapped_R (region_rename e region)
  rw [mapped_A] at new_region
  have new_minimal : Minimal G (Renaming.clause e C) := by
    simpa only [base] using minimal_rename e minimal
  obtain ⟨M,member,subset⟩ := child _ new_region (normalized_rename e normalized) new_minimal
  refine ⟨Renaming.clause e.symm M,catalog_back M member,?_⟩
  have mapped : Renaming.clause e.symm M ⊆ Renaming.clause e.symm (Renaming.clause e C) :=
    Finset.map_subset_map.mpr subset
  simpa only [clause_inverse] using mapped

theorem semantic_catalog_cover [Fintype V] {G Cat : Set (Clause V)}
    (root : Sem G Cat (Finset.univ.toList) ∅) :
    ∀ C, IsRUP G C → (¬ ∃ l ∈ C, negLit l ∈ C) → ∃ M ∈ Cat, M ⊆ C := by
  intro C legal normalized
  obtain ⟨M,subset,minimal⟩ := minimal_subclause legal
  have normalM : ¬ ∃ l ∈ M, negLit l ∈ M := by
    rintro ⟨l,hp,hn⟩
    exact normalized ⟨l,subset hp,subset hn⟩
  obtain ⟨N,member,sub⟩ := root M
    ⟨Finset.empty_subset _,fun l _ => Or.inr (by simp)⟩ normalM minimal
  exact ⟨N,member,sub.trans subset⟩

end RUPResearch.CatalogCoverage

#print axioms RUPResearch.CatalogCoverage.sem_rename
#print axioms RUPResearch.CatalogCoverage.semantic_catalog_cover
