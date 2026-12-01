import KernelSupport

namespace RUPResearch.KernelCertificate
open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208
variable {V : Type} [DecidableEq V]

theorem good_php_transport {m n : ℕ} (ep : Equiv.Perm (Fin m)) (eh : Equiv.Perm (Fin n))
    (U T : Finset (Literal (Fin m × Fin n)))
    (mapped : Renaming.clause (Equiv.prodCongr ep eh) U = T)
    (good : Good (phpList m n) U) : Good (phpList m n) T := by
  have closed : Closed (PHP m n) (↑U : Set (Literal (Fin m × Fin n))) := by
    rw [← phpList_formula]; exact good.1
  have calm : Calm (PHP m n) (↑U : Set (Literal (Fin m × Fin n))) := by
    rw [← phpList_formula]; exact good.2.1
  have consistent : Cons (↑U : Set (Literal (Fin m × Fin n))) := good.2.2
  have hc := Renaming.closed (Equiv.prodCongr ep eh) closed
  have hk := Renaming.calm (Equiv.prodCongr ep eh) calm
  have hn := Renaming.consistent (Equiv.prodCongr ep eh) consistent
  rw [Renaming.formula_php, assumptions_finset, mapped] at hc hk
  rw [assumptions_finset, mapped] at hn
  rw [← phpList_formula] at hc hk
  exact ⟨hc,hk,hn⟩

theorem good_cons {G : List (Clause V)} {C : Clause V} {U : Finset (Literal V)}
    (base : Good G U) (extra : Good [C] U) : Good (C::G) U := by
  refine ⟨?_, ?_, base.2.2⟩
  · intro D hd
    rcases List.mem_cons.mp hd with rfl | old
    · exact extra.1 D (by simp)
    · exact base.1 D old
  · intro D hd
    rcases List.mem_cons.mp hd with rfl | old
    · exact extra.2.1 D (by simp)
    · exact base.2.1 D old

theorem good_php_insert {m n : ℕ} {C : Clause (Fin m × Fin n)}
    {U : Finset (Literal (Fin m × Fin n))}
    (base : Good (phpList m n) U) (extra : Good [C] U) :
    RobS (insert C (PHP m n)) 0 (↑U : Set (Literal (Fin m × Fin n))) := by
  have result := good_rob0 (good_cons base extra)
  have same : {D | D ∈ C :: phpList m n} = insert C (PHP m n) := by
    rw [← phpList_formula]; ext D; simp
  simpa only [same] using result

-- An already satisfied learned clause is harmless at every robustness depth.
-- The same literal stays in the assumptions along every continuation branch.
theorem rob_add_satisfied {G : Set (Clause V)} {C : Clause V} {l : Literal V}
    (member : l ∈ C) : ∀ k A, l ∈ A → RobS G k A → RobS (insert C G) k A := by
  intro k
  induction k with
  | zero =>
    rintro A ha ⟨U,includes,hc,hk,hn⟩
    have hu := includes ha
    refine ⟨U,includes,?_,?_,hn⟩
    · intro D hd m hm forced
      rcases Set.mem_insert_iff.mp hd with rfl | old
      · by_cases same : l = m
        · simpa [same] using hu
        · exact False.elim (hn l hu (forced l member same))
      · exact hc D old m hm forced
    · intro D hd
      rcases Set.mem_insert_iff.mp hd with rfl | old
      · exact ⟨l,member,hn l hu⟩
      · exact hk D old
  | succ k ih =>
    intro A ha robust
    refine ⟨ih A ha robust.1,?_⟩
    intro m
    rcases robust.2 m with negative | positive
    · exact Or.inl (ih _ (Or.inl ha) negative)
    · exact Or.inr (ih _ (Or.inl ha) positive)

end RUPResearch.KernelCertificate
#print axioms RUPResearch.KernelCertificate.good_php_transport
#print axioms RUPResearch.KernelCertificate.good_php_insert
#print axioms RUPResearch.KernelCertificate.rob_add_satisfied
