import Mathlib.Tactic
import PEqualNP.Defs.SearchRUP

/-!
Generic robustness definitions, copied verbatim from maximedelboo's L_meta_9208
(PR #14596) as reused in the released lower-eight proof, plus two small generic
lemmas (`rob0_mono`, `rob_of_defaults`) from this independent study.
No PHP-specific content.
-/

namespace PEqualNP.Outside.L_pcx_726

open PEqualNP.ProofComplexity PEqualNP.Search

section Robustness
variable {W : Type}

def Closed (G : Set (Clause W)) (U : Set (Literal W)) : Prop :=
  ∀ D ∈ G, ∀ l ∈ D, (∀ l' ∈ D, l' ≠ l → negLit l' ∈ U) → l ∈ U

def Calm (G : Set (Clause W)) (U : Set (Literal W)) : Prop :=
  ∀ D ∈ G, ∃ l ∈ D, negLit l ∉ U

def Cons (U : Set (Literal W)) : Prop := ∀ l ∈ U, negLit l ∉ U

def RobS (G0 : Set (Clause W)) : ℕ → Set (Literal W) → Prop
  | 0, S => ∃ U, S ⊆ U ∧ Closed G0 U ∧ Calm G0 U ∧ Cons U
  | k+1, S => RobS G0 k S ∧ ∀ m : Literal W, RobS G0 k (S ∪ {negLit m}) ∨ RobS G0 k (S ∪ {m})

theorem rob0_mono {G : Set (Clause W)} {S T : Set (Literal W)} (h : S ⊆ T)
    (r : RobS G 0 T) : RobS G 0 S := by
  obtain ⟨U, hU, h1, h2, h3⟩ := r
  exact ⟨U, h.trans hU, h1, h2, h3⟩

/-- Default-literal lemma: if every addition of at most `k` default literals
(one polarity of each variable is listed) keeps a level-0 witness, then the
state is `k`-robust. -/
theorem rob_of_defaults {G : Set (Clause W)} (L : List (Literal W))
    (cover : ∀ m : Literal W, m ∈ L ∨ negLit m ∈ L) :
    ∀ (k : ℕ) (S : Set (Literal W)),
      (∀ T : List (Literal W), (∀ x ∈ T, x ∈ L) → T.length ≤ k →
        RobS G 0 (S ∪ {x | x ∈ T})) → RobS G k S := by
  intro k
  induction k with
  | zero =>
    intro S h
    have key := h [] (by simp) (by simp)
    have same : S ∪ {x | x ∈ ([] : List (Literal W))} = S := by ext x; simp
    rwa [same] at key
  | succ k ih =>
    intro S h
    have step : ∀ n ∈ L, RobS G k (S ∪ {n}) := by
      intro n hn
      apply ih
      intro T hT hl
      have key := h (n :: T)
        (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hn
          · exact hT x hx)
        (by simp; omega)
      have same : S ∪ {n} ∪ {x | x ∈ T} = S ∪ {x | x ∈ n :: T} := by
        ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq, List.mem_cons]
        tauto
      rw [same]; exact key
    refine ⟨ih S (fun T hT hl => h T hT (by omega)), fun m => ?_⟩
    rcases cover m with hm | hm
    · exact Or.inr (step m hm)
    · exact Or.inl (step _ hm)

end Robustness

end PEqualNP.Outside.L_pcx_726
