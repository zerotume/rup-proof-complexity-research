import RobDefs

/-!
Lemma R-cores (independent study, Claude, 2026-12-02). Generic: any variable type
with decidable equality, any clause set `G`. No PHP-specific content.

* `rob_forced` (F1): a literal forced by one clause can be added for free.
* `forced_of_direct` (F2): if adding `x` directly falsifies a clause, `¬x` is forced.
* `rob_defaults_direct` (Lemma A): default-literal robustness with direct excusal.
* `rob_cores` (Lemma R-cores): additionally, explicit cores with escape branches.
See R_CORES.md for the mathematical statement and the numerical premises.
-/

namespace PEqualNP.Outside.L_pcx_726

open PEqualNP.ProofComplexity PEqualNP.Search

section RCores
variable {W : Type} [DecidableEq W]

theorem negLit_negLit' (l : Literal W) : negLit (negLit l) = l := by
  simp [negLit]

/-- `X` makes every literal of some clause of `G` false. -/
def Direct (G : Set (Clause W)) (X : Set (Literal W)) : Prop :=
  ∃ D ∈ G, ∀ l ∈ D, negLit l ∈ X

/-- F1: a literal forced through a single clause can be assumed for free. -/
theorem rob_forced {G : Set (Clause W)} {l : Literal W} :
    ∀ (k : ℕ) (X : Set (Literal W)),
      (∃ D ∈ G, l ∈ D ∧ ∀ l' ∈ D, l' ≠ l → negLit l' ∈ X) →
      RobS G k X → RobS G k (X ∪ {l}) := by
  intro k
  induction k with
  | zero =>
    rintro X ⟨D, hD, hl, hf⟩ ⟨U, hXU, hc, hk, hn⟩
    refine ⟨U, Set.union_subset hXU ?_, hc, hk, hn⟩
    rw [Set.singleton_subset_iff]
    exact hc D hD l hl (fun l' hl' ne => hXU (hf l' hl' ne))
  | succ k ih =>
    rintro X hforce ⟨prev, br⟩
    refine ⟨ih X hforce prev, fun m => ?_⟩
    have lift : ∀ y : Literal W, RobS G k (X ∪ {y}) → RobS G k (X ∪ {l} ∪ {y}) := by
      intro y r
      obtain ⟨D, hD, hl, hf⟩ := hforce
      have r' := ih (X ∪ {y}) ⟨D, hD, hl, fun l' hl' ne => Set.mem_union_left _ (hf l' hl' ne)⟩ r
      have e : X ∪ {y} ∪ {l} = X ∪ {l} ∪ {y} := Set.union_right_comm _ _ _
      rwa [e] at r'
    exact (br m).imp (lift _) (lift _)

/-- F2: direct falsification after adding `x` means `¬x` is forced by one clause. -/
theorem forced_of_direct {G : Set (Clause W)} {X : Set (Literal W)} {x : Literal W}
    (h : Direct G (X ∪ {x})) (hn : ¬ Direct G X) :
    ∃ D ∈ G, negLit x ∈ D ∧ ∀ l' ∈ D, l' ≠ negLit x → negLit l' ∈ X := by
  obtain ⟨D, hD, hall⟩ := h
  have ex : ∃ l0 ∈ D, negLit l0 ∉ X := by
    by_contra hno
    push_neg at hno
    exact hn ⟨D, hD, hno⟩
  obtain ⟨l0, hl0, hnx⟩ := ex
  have e : negLit l0 = x := by
    rcases hall l0 hl0 with h1 | h1
    · exact absurd h1 hnx
    · exact Set.mem_singleton_iff.mp h1
  have e' : l0 = negLit x := by rw [← e, negLit_negLit']
  refine ⟨D, hD, e' ▸ hl0, fun l' hl' ne => ?_⟩
  rcases hall l' hl' with h1 | h1
  · exact h1
  · have h1' := Set.mem_singleton_iff.mp h1
    exact absurd (by rw [← h1', negLit_negLit']) ne

/-- Lemma A: defaults with direct excusal, from an arbitrary root `S`. -/
theorem rob_defaults_direct {G : Set (Clause W)} (L : Finset (Literal W))
    (cover : ∀ m : Literal W, m ∈ L ∨ negLit m ∈ L) :
    ∀ (k : ℕ) (S : Set (Literal W)), ¬ Direct G S →
      (∀ T : Finset (Literal W), T ⊆ L → T.card ≤ k → (∀ t ∈ T, negLit t ∉ S) →
        Direct G (S ∪ ↑T) ∨ RobS G 0 (S ∪ ↑T)) →
      RobS G k S := by
  intro k
  induction k with
  | zero =>
    intro S hS h
    rcases h ∅ (Finset.empty_subset _) (by simp) (by simp) with h1 | h1
    · exact absurd (by simpa using h1) hS
    · simpa using h1
  | succ k ih =>
    intro S hS h
    have base : RobS G k S := ih S hS (fun T hT hc hneg => h T hT (by omega) hneg)
    have step : ∀ n ∈ L, RobS G k (S ∪ {n}) ∨ RobS G k (S ∪ {negLit n}) := by
      intro n hnL
      by_cases h1 : n ∈ S
      · left; rwa [Set.union_singleton, Set.insert_eq_of_mem h1]
      by_cases h2 : negLit n ∈ S
      · right; rwa [Set.union_singleton, Set.insert_eq_of_mem h2]
      by_cases h3 : Direct G (S ∪ {n})
      · right; exact rob_forced k S (forced_of_direct h3 hS) base
      by_cases h4 : Direct G (S ∪ {negLit n})
      · left
        have f := forced_of_direct h4 hS
        rw [negLit_negLit'] at f
        exact rob_forced k S f base
      left
      apply ih (S ∪ {n}) h3
      intro T hT hc hneg
      have key := h (insert n T) (Finset.insert_subset hnL hT)
        (le_trans (Finset.card_insert_le n T) (by omega))
        (by
          intro t ht
          rcases Finset.mem_insert.mp ht with rfl | ht
          · exact h2
          · exact fun hx => hneg t ht (Set.mem_union_left _ hx))
      have e : S ∪ {n} ∪ ↑T = S ∪ ↑(insert n T) := by
        rw [Finset.coe_insert]
        ext x
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff, Finset.mem_coe]
        tauto
      rwa [e]
    refine ⟨base, fun m => ?_⟩
    rcases cover m with hm | hm
    · rcases step m hm with r | r
      · exact Or.inr r
      · exact Or.inl r
    · rcases step _ hm with r | r
      · exact Or.inl r
      · rw [negLit_negLit'] at r; exact Or.inr r

/-- Lemma R-cores: default literals, direct excusal, and escape cores. -/
theorem rob_cores {G : Set (Clause W)} (L : Finset (Literal W))
    (cover : ∀ m : Literal W, m ∈ L ∨ negLit m ∈ L)
    (nocomp : ∀ t ∈ L, negLit t ∉ L)
    (Cores : Finset (Finset (Literal W))) (K : ℕ)
    (esc : ∀ B ∈ Cores, ∀ n ∈ B, ∀ T : Finset (Literal W), T ⊆ L → T.card + B.card ≤ K →
      (∀ t ∈ T, negLit t ∉ (↑(B.erase n) ∪ {negLit n} : Set (Literal W))) →
      Direct G (↑(B.erase n) ∪ {negLit n} ∪ ↑T) ∨
        RobS G 0 (↑(B.erase n) ∪ {negLit n} ∪ ↑T)) :
    ∀ (k : ℕ) (S : Finset (Literal W)), S ⊆ L → S.card + k ≤ K → ¬ Direct G ↑S →
      (∀ B ∈ Cores, ¬ B ⊆ S) →
      (∀ T : Finset (Literal W), T ⊆ L → T.card ≤ k →
        Direct G ↑(S ∪ T) ∨ (∃ B ∈ Cores, B ⊆ S ∪ T) ∨ RobS G 0 ↑(S ∪ T)) →
      RobS G k ↑S := by
  intro k
  induction k with
  | zero =>
    intro S _ _ hS hcore h
    rcases h ∅ (Finset.empty_subset _) (by simp) with h1 | ⟨B, hB, hsub⟩ | h1
    · exact absurd (by simpa using h1) hS
    · exact absurd (by simpa using hsub) (hcore B hB)
    · simpa using h1
  | succ k ih =>
    intro S hSL hK hS hcore h
    have base : RobS G k ↑S :=
      ih S hSL (by omega) hS hcore (fun T hT hc => h T hT (by omega))
    have step : ∀ n ∈ L, RobS G k (↑S ∪ {n}) ∨ RobS G k (↑S ∪ {negLit n}) := by
      intro n hnL
      by_cases h1 : n ∈ S
      · left; rwa [Set.union_singleton, Set.insert_eq_of_mem (Finset.mem_coe.mpr h1)]
      by_cases h3 : Direct G (↑S ∪ {n})
      · right; exact rob_forced k _ (forced_of_direct h3 hS) base
      by_cases h4 : Direct G (↑S ∪ {negLit n})
      · left
        have f := forced_of_direct h4 hS
        rw [negLit_negLit'] at f
        exact rob_forced k _ f base
      have eS : (↑(insert n S) : Set (Literal W)) = ↑S ∪ {n} := by
        rw [Finset.coe_insert, Set.union_singleton]
      by_cases h5 : ∃ B ∈ Cores, B ⊆ insert n S
      · -- escape: take the opposite literal and use Lemma A at the escape root
        right
        obtain ⟨B, hB, hsub⟩ := h5
        have hnB : n ∈ B := by
          by_contra hn
          apply hcore B hB
          intro x hx
          rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
          · exact absurd hx hn
          · exact hx'
        have hBS : B.erase n ⊆ S := by
          intro x hx
          rcases Finset.mem_insert.mp (hsub (Finset.mem_of_mem_erase hx)) with rfl | hx'
          · exact absurd rfl (Finset.ne_of_mem_erase hx)
          · exact hx'
        have hBL : B ⊆ L := fun x hx => by
          rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
          · exact hnL
          · exact hSL hx'
        have eq : (↑S ∪ {negLit n} : Set (Literal W)) =
            ↑(B.erase n) ∪ {negLit n} ∪ ↑(S \ B.erase n) := by
          ext x
          simp only [Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff, Finset.mem_sdiff]
          constructor
          · rintro (hx | hx)
            · by_cases hxb : x ∈ B.erase n
              · exact Or.inl (Or.inl hxb)
              · exact Or.inr ⟨hx, hxb⟩
            · exact Or.inl (Or.inr hx)
          · rintro ((hx | hx) | ⟨hx, -⟩)
            · exact Or.inl (hBS hx)
            · exact Or.inr hx
            · exact Or.inl hx
        rw [eq]
        apply rob_defaults_direct L cover k
        · rw [← eq]; exact h4
        · intro T hT hc hneg
          have u1 := Finset.card_union_add_card_inter (S \ B.erase n) (B.erase n)
          have u2 : (S \ B.erase n) ∩ B.erase n = ∅ := Finset.sdiff_inter_self _ _
          have u3 : ((S \ B.erase n) ∪ B.erase n).card ≤ S.card :=
            Finset.card_le_card (Finset.union_subset (fun x hx => (Finset.mem_sdiff.mp hx).1) hBS)
          rw [u2, Finset.card_empty] at u1
          have u4 := Finset.card_erase_add_one hnB
          have u5 := Finset.card_union_le (S \ B.erase n) T
          have r := esc B hB n hnB ((S \ B.erase n) ∪ T)
            (Finset.union_subset (fun x hx => hSL (Finset.mem_sdiff.mp hx).1) hT)
            (by omega)
            (by
              intro t ht
              rcases Finset.mem_union.mp ht with ht | ht
              · have htS : t ∈ S := (Finset.mem_sdiff.mp ht).1
                rintro (hx | hx)
                · exact nocomp t (hSL htS) (hBL (Finset.mem_of_mem_erase (Finset.mem_coe.mp hx)))
                · have e1 : negLit t = negLit n := Set.mem_singleton_iff.mp hx
                  have e2 : t = n := by rw [← negLit_negLit' t, e1, negLit_negLit']
                  exact h1 (e2 ▸ htS)
              · exact fun hx => hneg t ht (Set.mem_union_left _ hx))
          have e : (↑(B.erase n) ∪ {negLit n} ∪ ↑((S \ B.erase n) ∪ T) : Set (Literal W)) =
              ↑(B.erase n) ∪ {negLit n} ∪ ↑(S \ B.erase n) ∪ ↑T := by
            rw [Finset.coe_union, Set.union_assoc (↑(B.erase n) ∪ {negLit n})]
          rwa [e] at r
      · -- ordinary default branch
        left
        rw [← eS]
        apply ih (insert n S) (Finset.insert_subset hnL hSL)
          (le_trans (Nat.add_le_add_right (Finset.card_insert_le n S) k) (by omega))
          (by rw [eS]; exact h3) (fun B hB hsub => h5 ⟨B, hB, hsub⟩)
        intro T hT hc
        have e : S ∪ insert n T = insert n S ∪ T := by
          rw [Finset.union_insert, Finset.insert_union]
        rcases h (insert n T) (Finset.insert_subset hnL hT)
            (le_trans (Finset.card_insert_le n T) (by omega)) with r | r | r
        · rw [e] at r; exact Or.inl r
        · rw [e] at r; exact Or.inr (Or.inl r)
        · rw [e] at r; exact Or.inr (Or.inr r)
    refine ⟨base, fun m => ?_⟩
    rcases cover m with hm | hm
    · rcases step m hm with r | r
      · exact Or.inr r
      · exact Or.inl r
    · rcases step _ hm with r | r
      · exact Or.inl r
      · rw [negLit_negLit'] at r; exact Or.inr r

/-- Root form: robustness from the empty assumption set. -/
theorem rob_cores_root {G : Set (Clause W)} (L : Finset (Literal W))
    (cover : ∀ m : Literal W, m ∈ L ∨ negLit m ∈ L)
    (nocomp : ∀ t ∈ L, negLit t ∉ L)
    (Cores : Finset (Finset (Literal W))) (K : ℕ)
    (esc : ∀ B ∈ Cores, ∀ n ∈ B, ∀ T : Finset (Literal W), T ⊆ L → T.card + B.card ≤ K →
      (∀ t ∈ T, negLit t ∉ (↑(B.erase n) ∪ {negLit n} : Set (Literal W))) →
      Direct G (↑(B.erase n) ∪ {negLit n} ∪ ↑T) ∨
        RobS G 0 (↑(B.erase n) ∪ {negLit n} ∪ ↑T))
    (nonempty : ∀ B ∈ Cores, B.Nonempty)
    (hne : ¬ Direct G ∅)
    (main : ∀ T : Finset (Literal W), T ⊆ L → T.card ≤ K →
      Direct G ↑T ∨ (∃ B ∈ Cores, B ⊆ T) ∨ RobS G 0 ↑T) :
    RobS G K ∅ := by
  have r := rob_cores L cover nocomp Cores K esc K ∅ (Finset.empty_subset _) (by simp)
    (by simpa using hne)
    (fun B hB hsub => by
      obtain ⟨x, hx⟩ := nonempty B hB
      exact absurd (hsub hx) (Finset.notMem_empty x))
    (fun T hT hc => by simpa using main T hT hc)
  simpa using r

end RCores

end PEqualNP.Outside.L_pcx_726
