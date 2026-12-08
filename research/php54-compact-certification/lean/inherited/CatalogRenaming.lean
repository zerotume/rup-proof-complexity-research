import StateModel
import CatalogCoverage

namespace RUPResearch.CatalogCoverage
open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208
variable {V W : Type} [DecidableEq V] [DecidableEq W]

theorem clause_variableMap (e : V ≃ W) (C : Clause V) :
    Renaming.clause e C = VariableMap.clause e C := by
  ext l
  rw [VariableMap.mem_clause]
  constructor
  · intro member
    obtain ⟨k,hk,eq⟩ := Finset.mem_map.mp member
    exact ⟨k,hk,eq⟩
  · rintro ⟨k,hk,eq⟩
    exact Finset.mem_map.mpr ⟨k,hk,eq⟩

theorem formula_variableMap (e : V ≃ W) (G : Set (Clause V)) :
    Renaming.formula e G = VariableMap.state e G := by
  unfold Renaming.formula VariableMap.state
  congr 1
  funext C
  exact clause_variableMap e C

theorem rup_rename (e : V ≃ W) {G : Set (Clause V)} {C : Clause V} (legal : IsRUP G C) :
    IsRUP (Renaming.formula e G) (Renaming.clause e C) := by
  rw [clause_variableMap, formula_variableMap]
  exact VariableMap.rup_map e legal

@[simp] theorem literal_inverse (e : V ≃ W) (l : Literal V) :
    Renaming.literal e.symm (Renaming.literal e l) = l := by
  rcases l with ⟨v,b⟩
  simp [Renaming.literal]

@[simp] theorem clause_inverse (e : V ≃ W) (C : Clause V) :
    Renaming.clause e.symm (Renaming.clause e C) = C := by
  ext l
  constructor
  · intro member
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp member
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hk
    change Renaming.literal e.symm (Renaming.literal e j) ∈ C
    simpa only [literal_inverse] using hj
  · intro member
    exact Finset.mem_map.mpr ⟨Renaming.literal e l,
      Finset.mem_map.mpr ⟨l,member,rfl⟩,literal_inverse e l⟩

theorem clause_erase (e : V ≃ W) (C : Clause V) (l : Literal V) :
    Renaming.clause e (C.erase l) = (Renaming.clause e C).erase (Renaming.literal e l) :=
  Finset.map_erase (Renaming.literal e).toEmbedding C l

@[simp] theorem formula_inverse (e : V ≃ W) (G : Set (Clause V)) :
    Renaming.formula e.symm (Renaming.formula e G) = G := by
  ext C
  constructor
  · rintro ⟨_,⟨D,hd,rfl⟩,eq⟩
    have equal : D = C := by simpa only [clause_inverse] using eq
    exact equal ▸ hd
  · intro member
    exact ⟨Renaming.clause e C,⟨C,member,rfl⟩,clause_inverse e C⟩

theorem minimal_rename (e : V ≃ W) {G : Set (Clause V)} {C : Clause V}
    (minimal : Minimal G C) : Minimal (Renaming.formula e G) (Renaming.clause e C) := by
  refine ⟨rup_rename e minimal.1, ?_⟩
  intro l member legal
  obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp member
  change IsRUP (Renaming.formula e G) ((Renaming.clause e C).erase (Renaming.literal e k)) at legal
  apply minimal.2 k hk
  have reverse := rup_rename e.symm legal
  simpa only [formula_inverse, clause_erase, clause_inverse, literal_inverse] using reverse

theorem normalized_rename (e : V ≃ W) {C : Clause V}
    (normalized : ¬ ∃ l ∈ C, negLit l ∈ C) :
    ¬ ∃ l ∈ Renaming.clause e C, negLit l ∈ Renaming.clause e C := by
  rintro ⟨l,member,opposite⟩
  obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp member
  change negLit (Renaming.literal e k) ∈ Renaming.clause e C at opposite
  apply normalized
  refine ⟨k,hk,?_⟩
  apply (Renaming.mem_clause e C (negLit k)).1
  simpa only [Renaming.literal_neg] using opposite

end RUPResearch.CatalogCoverage

#print axioms RUPResearch.CatalogCoverage.minimal_rename
