import SourceRobustness

-- Independent contribution by Claude; copied unchanged from the read-only audit.
-- AuditGlue.part.lean SHA256 3ecc607e0b9a09b399b696fe1b9b5a39f3f5a31556a678fb3c8da70785017958

-- ===================== AUDIT ADDITIONS (independent; not research code) =====================
-- Mechanises LOWER_BOUND_8.md sections B and E: the reduction from the finite obligations
-- (base robustness, catalog coverage, per-catalog-clause robustness) to the repository-format
-- statement  ¬ ∃ ρ, IsRUPRun F ρ ∧ ∅ ∈ ρ ∧ ρ.length ≤ 7.
namespace AuditGlue
open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208
variable {W : Type}

theorem db_concat (F : Set (Clause W)) (C : Clause W) (ρ : List (Clause W)) :
    F ∪ {D | D ∈ ρ ++ [C]} = (F ∪ {C}) ∪ {D | D ∈ ρ} := by
  ext D
  simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_append, List.mem_singleton,
    Set.mem_singleton_iff]
  tauto

theorem run_concat {F : Set (Clause W)} {C : Clause W} :
    ∀ {ρ : List (Clause W)}, IsRUPRun F (ρ ++ [C]) → IsRUP F C ∧ IsRUPRun (F ∪ {C}) ρ
  | [], h => by
      simp only [List.nil_append] at h
      cases h with
      | learn _ hC => exact ⟨by simpa using hC, IsRUPRun.nil⟩
  | D :: ρ, h => by
      rw [List.cons_append] at h
      cases h with
      | learn h' hD =>
        obtain ⟨hC, hρ⟩ := run_concat h'
        refine ⟨hC, IsRUPRun.learn hρ ?_⟩
        rwa [db_concat] at hD

theorem extract_empty {G : Set (Clause W)} {ρ : List (Clause W)} (run : IsRUPRun G ρ)
    (mem : (∅ : Clause W) ∈ ρ) :
    ∃ β, IsRUPRun G β ∧ IsRUP (G ∪ {D | D ∈ β}) ∅ ∧ β.length < ρ.length := by
  induction run with
  | nil => simp at mem
  | @learn ρ C hρ hC ih =>
    by_cases hin : (∅ : Clause W) ∈ ρ
    · obtain ⟨β, h1, h2, h3⟩ := ih hin
      exact ⟨β, h1, h2, by simp only [List.length_cons]; omega⟩
    · have hCe : C = ∅ := by
        rcases List.mem_cons.mp mem with h | h
        · exact h.symm
        · exact absurd h hin
      subst hCe
      exact ⟨ρ, hρ, hC, by simp⟩

/-- Section B, exactly as needed: base robustness + first-clause robustness exclude
every repository-format refutation of length ≤ 7. -/
theorem section_B (F : Set (Clause W))
    (base : RobS F 5 ∅)
    (first : ∀ C : Clause W, IsRUP F C → RobS (F ∪ {C}) 5 ∅) :
    ¬ ∃ ρ : List (Clause W), IsRUPRun F ρ ∧ (∅ : Clause W) ∈ ρ ∧ ρ.length ≤ 7 := by
  rintro ⟨ρ, run, mem, len⟩
  obtain ⟨β, hβ, hconf, hlen⟩ := extract_empty run mem
  rcases List.eq_nil_or_concat β with rfl | ⟨L, C, rfl⟩
  · exact no_short_completion base IsRUPRun.nil (by simp) hconf
  · rw [List.concat_eq_append] at hβ hconf hlen
    obtain ⟨hC, hL⟩ := run_concat hβ
    refine no_short_completion (first C hC) hL ?_ ?_
    · simp only [List.length_append, List.length_singleton] at hlen; omega
    · rwa [db_concat] at hconf

/-- Section E: tautologies via the base certificate, non-tautologies via a covering
catalog and formula domination. -/
theorem section_E (F : Set (Clause W)) (Cat : Set (Clause W))
    (base : RobS F 5 ∅)
    (cover : ∀ C : Clause W, IsRUP F C → (¬ ∃ l ∈ C, negLit l ∈ C) → ∃ M ∈ Cat, M ⊆ C)
    (certs : ∀ M ∈ Cat, RobS (F ∪ {M}) 5 ∅) :
    ∀ C : Clause W, IsRUP F C → RobS (F ∪ {C}) 5 ∅ := by
  intro C hC
  by_cases taut : ∃ l ∈ C, negLit l ∈ C
  · rw [Set.union_singleton]
    exact rob_add_taut taut 5 ∅ base
  · obtain ⟨M, hM, sub⟩ := cover C hC taut
    refine rob_formula_dom (strong := F ∪ {M}) ?_ 5 ∅ (certs M hM)
    intro D hD
    rcases hD with hD | hD
    · exact ⟨D, Or.inl hD, fun _ h => h⟩
    · rw [Set.mem_singleton_iff] at hD
      subst hD
      exact ⟨M, Or.inr rfl, sub⟩

/-- The full conditional lower bound 8 for the repository's PHP(5,4). The three hypotheses
are exactly the finite obligations discharged OUTSIDE Lean (Python certificates + catalog). -/
theorem php54_ge8_conditional (Cat : Set (Clause (Fin 5 × Fin 4)))
    (base : RobS (PHP 5 4) 5 ∅)
    (cover : ∀ C, IsRUP (PHP 5 4) C → (¬ ∃ l ∈ C, negLit l ∈ C) → ∃ M ∈ Cat, M ⊆ C)
    (certs : ∀ M ∈ Cat, RobS (PHP 5 4 ∪ {M}) 5 ∅) :
    ¬ ∃ ρ : List (Clause (Fin 5 × Fin 4)), IsRUPRun (PHP 5 4) ρ ∧ ∅ ∈ ρ ∧ ρ.length ≤ 7 :=
  section_B _ base (section_E _ Cat base cover certs)

/-- Sanity: the hypotheses are not vacuous in the sense that `base` alone is NOT enough to
reach 8; it only gives the repository's existing 7 (length ≤ 6 excluded). -/
theorem base_gives_7 (F : Set (Clause W)) (base : RobS F 5 ∅) :
    ¬ ∃ ρ : List (Clause W), IsRUPRun F ρ ∧ (∅ : Clause W) ∈ ρ ∧ ρ.length ≤ 6 := by
  rintro ⟨ρ, run, mem, len⟩
  obtain ⟨β, hβ, hconf, hlen⟩ := extract_empty run mem
  exact no_short_completion base hβ (by omega) hconf

end AuditGlue

#print axioms AuditGlue.section_B
#print axioms AuditGlue.section_E
#print axioms AuditGlue.php54_ge8_conditional
#print axioms AuditGlue.base_gives_7
