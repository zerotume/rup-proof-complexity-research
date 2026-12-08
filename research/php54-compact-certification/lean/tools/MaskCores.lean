import MaskGeneric
import RCores

/-!
Generic bridge from mask enumerations to the hypotheses of Lemma R-cores
(independent study, Claude, 2026-12-03). No PHP content.

* `denP_extend`, `denP_masks`: decoding of masks produced by `Covered`/`mP`/`mN`.
* `main_of_covered`: hypothesis (H1) of `rob_cores_root` from one enumeration.
* `esc_of_covered`: one escape obligation (Esc) from an enumeration at the escape root.
* `escAllB` / `escAll_sound`: all escapes of a core list checked by one Boolean.
* `unitOne`: generic untrusted one-clause propagation step (proposer only).
-/

namespace PEqualNP.Outside.L_pcx_726

open PEqualNP.ProofComplexity PEqualNP.Search

section MaskCores
variable {W : Type} [DecidableEq W]

theorem denP_extend (iv : W → ℕ) (hinj : Function.Injective iv) (S M : ℕ × ℕ) (V : Finset W)
    (h1 : M.1 = S.1)
    (h2 : ∀ i, M.2.testBit i = true ↔ (S.2.testBit i = true ∨ ∃ v ∈ V, iv v = i)) :
    denP iv M = denP iv S ∪ {l | l.2 = false ∧ l.1 ∈ V} := by
  ext ⟨v, b⟩
  cases b
  · show M.2.testBit (iv v) = true ↔ S.2.testBit (iv v) = true ∨ (false = false ∧ v ∈ V)
    rw [h2]
    constructor
    · rintro (h | ⟨w, hw, e⟩)
      · exact Or.inl h
      · exact Or.inr ⟨rfl, hinj e ▸ hw⟩
    · rintro (h | ⟨-, hv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨v, hv, rfl⟩
  · show M.1.testBit (iv v) = true ↔ S.1.testBit (iv v) = true ∨ (true = false ∧ v ∈ V)
    rw [h1]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨h, -⟩)
      · exact h
      · exact absurd h (by decide)

theorem denP_masks (iv : W → ℕ) (hinj : Function.Injective iv) (d : List (Literal W)) :
    denP iv (mP iv d, mN iv d) = ↑d.toFinset := by
  ext ⟨v, b⟩
  simp only [Finset.mem_coe, List.mem_toFinset]
  cases b
  · show (mN iv d).testBit (iv v) = true ↔ (v, false) ∈ d
    rw [mN_testBit]
    constructor
    · rintro ⟨⟨w, c⟩, hl, hc, e⟩
      simp only at hc e
      subst hc
      rw [hinj e] at hl
      exact hl
    · intro h; exact ⟨(v, false), h, rfl, rfl⟩
  · show (mP iv d).testBit (iv v) = true ↔ (v, true) ∈ d
    rw [mP_testBit]
    constructor
    · rintro ⟨⟨w, c⟩, hl, hc, e⟩
      simp only at hc e
      subst hc
      rw [hinj e] at hl
      exact hl
    · intro h; exact ⟨(v, true), h, rfl, rfl⟩

/-- Negative literals over `V` correspond to the negative members of `T`. -/
theorem image_neg (T : Finset (Literal W)) (hneg : ∀ t ∈ T, t.2 = false) (x : Literal W) :
    (x.2 = false ∧ x.1 ∈ T.image Prod.fst) ↔ x ∈ T := by
  constructor
  · rintro ⟨hb, hv⟩
    obtain ⟨t, ht, e⟩ := Finset.mem_image.mp hv
    have : t = x := Prod.ext e (by rw [hneg t ht, hb])
    exact this ▸ ht
  · intro h
    exact ⟨hneg _ h, Finset.mem_image.mpr ⟨_, h, rfl⟩⟩

/-- Hypothesis (H1) of `rob_cores_root` from one covering enumeration. -/
theorem main_of_covered (iv : W → ℕ) (hinj : Function.Injective iv) (L0 : List W)
    (hL0 : ∀ v, v ∈ L0) {G : Set (Clause W)} (D : Finset (Literal W))
    (hD : ∀ t ∈ D, t.2 = false) (Cores : Finset (Finset (Literal W))) (P : ℕ × ℕ → Prop)
    (K : ℕ) (hcov : Covered iv P L0 K (0, 0))
    (hleaf : ∀ M, P M → Direct G (denP iv M) ∨ (∃ B ∈ Cores, ↑B ⊆ denP iv M) ∨
      RobS G 0 (denP iv M)) :
    ∀ T : Finset (Literal W), T ⊆ D → T.card ≤ K →
      Direct G ↑T ∨ (∃ B ∈ Cores, B ⊆ T) ∨ RobS G 0 ↑T := by
  intro T hT hc
  have hneg : ∀ t ∈ T, t.2 = false := fun t ht => hD t (hT ht)
  obtain ⟨M, hP, hM1, hM2⟩ :=
    hcov (T.image Prod.fst) (fun v _ => hL0 v) (le_trans Finset.card_image_le hc)
  have eq : denP iv M = ↑T := by
    rw [denP_extend iv hinj (0, 0) M _ hM1 hM2]
    ext x
    have z : x ∉ denP iv ((0 : ℕ), (0 : ℕ)) := by
      rcases x with ⟨v, b⟩; cases b <;> simp [denP]
    simp only [Set.mem_union, Set.mem_setOf_eq, Finset.mem_coe, z, false_or]
    exact image_neg T hneg x
  rcases hleaf M hP with r | ⟨B, hB, hsub⟩ | r
  · left; rwa [eq] at r
  · right; left
    refine ⟨B, hB, ?_⟩
    rw [eq] at hsub
    exact Finset.coe_subset.mp hsub
  · right; right; rwa [eq] at r

/-- The literal list of the escape root `(B ∖ {n}) ∪ {¬n}`. -/
def escRoot (bl : List (Literal W)) (n : Literal W) : List (Literal W) :=
  bl.filter (fun l => l ≠ n) ++ [negLit n]

/-- One escape obligation (Esc) of `rob_cores_root` from an enumeration at its root. -/
theorem esc_of_covered (iv : W → ℕ) (hinj : Function.Injective iv) (L0 : List W)
    (hL0 : ∀ v, v ∈ L0) {G : Set (Clause W)} (D : Finset (Literal W))
    (hD : ∀ t ∈ D, t.2 = false) (P : ℕ × ℕ → Prop) (bl : List (Literal W))
    (hbl : ∀ l ∈ bl, l.2 = false) (n : Literal W) (hn : n ∈ bl) (k : ℕ)
    (hcov : Covered iv P (L0.erase n.1) k (mP iv (escRoot bl n), mN iv (escRoot bl n)))
    (hleaf : ∀ M, P M → Direct G (denP iv M) ∨ RobS G 0 (denP iv M)) :
    ∀ T : Finset (Literal W), T ⊆ D → T.card ≤ k →
      (∀ t ∈ T, negLit t ∉ (↑(bl.toFinset.erase n) ∪ {negLit n} : Set (Literal W))) →
      Direct G (↑(bl.toFinset.erase n) ∪ {negLit n} ∪ ↑T) ∨
        RobS G 0 (↑(bl.toFinset.erase n) ∪ {negLit n} ∪ ↑T) := by
  intro T hT hc hnegR
  have hneg : ∀ t ∈ T, t.2 = false := fun t ht => hD t (hT ht)
  have hn2 : n.2 = false := hbl n hn
  have hV : ∀ v ∈ T.image Prod.fst, v ∈ L0.erase n.1 := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
    have hne : t.1 ≠ n.1 := by
      intro e
      have ht' : t = n := Prod.ext e (by rw [hneg t ht, hn2])
      exact hnegR t ht (Set.mem_union_right _ (by rw [ht']; rfl))
    exact (List.mem_erase_of_ne hne).mpr (hL0 _)
  obtain ⟨M, hP, hM1, hM2⟩ := hcov (T.image Prod.fst) hV (le_trans Finset.card_image_le hc)
  have eq : denP iv M = ↑(bl.toFinset.erase n) ∪ {negLit n} ∪ ↑T := by
    rw [denP_extend iv hinj _ M _ hM1 hM2, denP_masks iv hinj]
    ext x
    simp only [Set.mem_union, Finset.mem_coe, List.mem_toFinset, escRoot, List.mem_append,
      List.mem_filter, List.mem_singleton, Finset.mem_erase, Set.mem_singleton_iff,
      Set.mem_setOf_eq, decide_eq_true_eq]
    rw [← image_neg T hneg x]
    tauto
  rcases hleaf M hP with r | r
  · left; rwa [eq] at r
  · right; rwa [eq] at r

/-- All escapes of a core list, one Boolean. -/
def escAllB (iv : W → ℕ) (leaf : ℕ × ℕ → ℕ × ℕ → Bool) (step : ℕ × ℕ → ℕ → ℕ × ℕ)
    (L0 : List W) (K : ℕ) (cores : List (List (Literal W))) : Bool :=
  cores.all (fun bl => bl.all (fun n =>
    enum leaf step ((L0.erase n.1).map iv) (K - bl.length)
      (mP iv (escRoot bl n), mN iv (escRoot bl n)) (mP iv (escRoot bl n), mN iv (escRoot bl n))))

theorem escAll_sound (iv : W → ℕ) (leaf : ℕ × ℕ → ℕ × ℕ → Bool) (step : ℕ × ℕ → ℕ → ℕ × ℕ)
    (L0 : List W) (K : ℕ) (cores : List (List (Literal W)))
    (h : escAllB iv leaf step L0 K cores = true) :
    ∀ bl ∈ cores, ∀ n ∈ bl, Covered iv (fun M => ∃ H, leaf M H = true) (L0.erase n.1)
      (K - bl.length) (mP iv (escRoot bl n), mN iv (escRoot bl n)) := by
  intro bl hbl n hn
  simp only [escAllB, List.all_eq_true] at h
  exact covered_of_enum iv leaf step _ _ _ _ (h bl hbl n hn)

/-- Untrusted one-clause unit propagation step (proposer only, never trusted). -/
def unitOne (c U : ℕ × ℕ) : ℕ × ℕ :=
  let fp := freeM c.1 U.2
  let fn := freeM c.2 U.1
  bif Nat.beq fn 0 && bnz fp && Nat.beq (Nat.land fp (fp - 1)) 0 then (Nat.lor U.1 fp, U.2)
  else bif Nat.beq fp 0 && bnz fn && Nat.beq (Nat.land fn (fn - 1)) 0 then (U.1, Nat.lor U.2 fn)
  else U

end MaskCores

end PEqualNP.Outside.L_pcx_726
