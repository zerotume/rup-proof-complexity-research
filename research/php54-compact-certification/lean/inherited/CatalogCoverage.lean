import SourceRobustness

-- Soundness of the conflict / UP-redundancy pruning used by Claude's
-- independent exhaustive catalog audit. The concrete coverage tree is NOT
-- supplied here; this file does not claim the numerical catalog is complete.
namespace RUPResearch.CatalogCoverage
open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208
variable {V : Type} [DecidableEq V]

def Minimal (G : Set (Clause V)) (C : Clause V) : Prop :=
  IsRUP G C ∧ ∀ l ∈ C, ¬ IsRUP G (C.erase l)

theorem minimal_subclause {G : Set (Clause V)} {C : Clause V} (legal : IsRUP G C) :
    ∃ M, M ⊆ C ∧ Minimal G M := by
  classical
  let P : ℕ → Prop := fun n => ∃ M, M ⊆ C ∧ IsRUP G M ∧ M.card = n
  have exists_n : ∃ n, P n := ⟨C.card,C,Finset.Subset.refl C,legal,rfl⟩
  obtain ⟨M, subset, proof, card⟩ := Nat.find_spec exists_n
  refine ⟨M, subset, proof, ?_⟩
  intro l member smaller
  have least := Nat.find_min' exists_n
    (show P (M.erase l).card from ⟨M.erase l,(Finset.erase_subset l M).trans subset,smaller,rfl⟩)
  have less := Finset.card_erase_lt_of_mem member
  omega

theorem prefix_independent {G : Set (Clause V)} {C A : Clause V}
    (minimal : Minimal G C) (subset : A ⊆ C) {l : Literal V} (member : l ∈ A) :
    ¬ UPForces G (negLit '' (↑(A.erase l) : Set (Literal V))) (negLit l) := by
  intro forced
  have small : A.erase l ⊆ C.erase l := Finset.erase_subset_erase l subset
  have lifted : UPForces G (negLit '' (↑(C.erase l) : Set (Literal V))) (negLit l) :=
    up_mono (Set.Subset.refl G) (Set.image_mono small) forced
  exact minimal.2 l (subset member) (rup_delete_redundant lifted minimal.1)

def Region (A : Clause V) (remaining : List V) (C : Clause V) : Prop :=
  A ⊆ C ∧ ∀ l ∈ C, l ∈ A ∨ l.1 ∈ remaining

theorem region_select {A C : Clause V} {remaining : List V} {v : V} {b : Bool}
    (region : Region A (v::remaining) C)
    (normalized : ¬ ∃ l ∈ C, negLit l ∈ C) (chosen : (v,b) ∈ C) :
    Region (insert (v,b) A) remaining C := by
  refine ⟨Finset.insert_subset chosen region.1, ?_⟩
  rintro ⟨w,s⟩ member
  rcases region.2 (w,s) member with old | allowed
  · exact Or.inl (Finset.mem_insert_of_mem old)
  · rcases List.mem_cons.mp allowed with equal | rest
    · change w = v at equal
      subst w
      by_cases same : s = b
      · subst s
        exact Or.inl (Finset.mem_insert_self _ _)
      · have opposite : s = !b := by cases s <;> cases b <;> simp_all
        exact False.elim (normalized ⟨(v,b),chosen,by simpa [negLit,opposite] using member⟩)
    · exact Or.inr rest

theorem region_skip {A C : Clause V} {remaining : List V} {v : V}
    (region : Region A (v::remaining) C) (negative : (v,false) ∉ C)
    (positive : (v,true) ∉ C) : Region A remaining C := by
  refine ⟨region.1, ?_⟩
  rintro ⟨w,s⟩ member
  rcases region.2 (w,s) member with old | allowed
  · exact Or.inl old
  · rcases List.mem_cons.mp allowed with equal | rest
    · change w = v at equal
      subst w
      cases s
      · exact False.elim (negative member)
      · exact False.elim (positive member)
    · exact Or.inr rest

inductive Cover (G Cat : Set (Clause V)) : List V → Clause V → Prop
  | hit {remaining A} : A ∈ Cat → Cover G Cat remaining A
  | redundant {remaining A l} : l ∈ A →
      UPForces G (negLit '' (↑(A.erase l) : Set (Literal V))) (negLit l) →
      Cover G Cat remaining A
  | leaf {A} : ¬ IsRUP G A → Cover G Cat [] A
  | split {remaining A v} : Cover G Cat remaining A →
      Cover G Cat remaining (insert (v,false) A) →
      Cover G Cat remaining (insert (v,true) A) → Cover G Cat (v::remaining) A

theorem cover_minimal {G Cat : Set (Clause V)} {remaining : List V} {A : Clause V}
    (tree : Cover G Cat remaining A) {C : Clause V} (region : Region A remaining C)
    (normalized : ¬ ∃ l ∈ C, negLit l ∈ C) (minimal : Minimal G C) :
    ∃ M ∈ Cat, M ⊆ C := by
  induction tree with
  | hit member => exact ⟨_, member, region.1⟩
  | redundant member forced => exact False.elim (prefix_independent minimal region.1 member forced)
  | @leaf A safe =>
    have equal : C = A := by
      apply Finset.Subset.antisymm _ region.1
      intro l member
      simpa using region.2 l member
    exact False.elim (safe (equal ▸ minimal.1))
  | @split remaining A v _ _ _ ih0 ihn ihp =>
    by_cases negative : (v,false) ∈ C
    · exact ihn (region_select region normalized negative)
    · by_cases positive : (v,true) ∈ C
      · exact ihp (region_select region normalized positive)
      · exact ih0 (region_skip region negative positive)

theorem catalog_cover [Fintype V] {G Cat : Set (Clause V)}
    (tree : Cover G Cat (Finset.univ.toList) ∅) :
    ∀ C, IsRUP G C → (¬ ∃ l ∈ C, negLit l ∈ C) → ∃ M ∈ Cat, M ⊆ C := by
  intro C legal normalized
  obtain ⟨M, subset, minimal⟩ := minimal_subclause legal
  have normalizedM : ¬ ∃ l ∈ M, negLit l ∈ M := by
    rintro ⟨l, pos, neg⟩
    exact normalized ⟨l,subset pos,subset neg⟩
  obtain ⟨N, member, sub⟩ := cover_minimal tree
    (C := M) ⟨Finset.empty_subset _, fun l _ => Or.inr (by simp)⟩ normalizedM minimal
  exact ⟨N, member, sub.trans subset⟩

end RUPResearch.CatalogCoverage

#print axioms RUPResearch.CatalogCoverage.prefix_independent
#print axioms RUPResearch.CatalogCoverage.catalog_cover
