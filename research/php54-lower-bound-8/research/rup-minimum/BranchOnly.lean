import KernelSupport

namespace RUPResearch.KernelCertificate
open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208
variable {V : Type} [DecidableEq V]

-- A single genuine branch already supplies the old-depth predecessor by
-- assumption weakening. Assigned variables need no separate dependencies.
theorem rob_succ_pending {G : Set (Clause V)} {k : ℕ} {A : Set (Literal V)}
    (pending : ∃ v : V, (v,false) ∉ A ∧ (v,true) ∉ A)
    (branches : ∀ v : V, (v,false) ∉ A → (v,true) ∉ A →
      RobS G k (A ∪ {(v,false)}) ∨ RobS G k (A ∪ {(v,true)})) :
    RobS G (k+1) A := by
  obtain ⟨v,hn,hp⟩ := pending
  have previous : RobS G k A := by
    rcases branches v hn hp with negative | positive
    · exact rob_assumptions_mono (fun _ h => Or.inl h) k negative
    · exact rob_assumptions_mono (fun _ h => Or.inl h) k positive
  apply rob_succ_vars previous
  intro w
  by_cases negative : (w,false) ∈ A
  · left
    apply rob_assumptions_mono _ k previous
    rintro l (ha | hl)
    · exact ha
    · exact Set.mem_singleton_iff.mp hl ▸ negative
  · by_cases positive : (w,true) ∈ A
    · right
      apply rob_assumptions_mono _ k previous
      rintro l (ha | hl)
      · exact ha
      · exact Set.mem_singleton_iff.mp hl ▸ positive
    · exact branches w negative positive

end RUPResearch.KernelCertificate
#print axioms RUPResearch.KernelCertificate.rob_succ_pending
