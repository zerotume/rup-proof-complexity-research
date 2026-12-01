-- Generic robustness theory reused verbatim from L_meta_9208, with attribution.
-- Source SHA256: 7225872f81b7a0810ecccd58a0b2c2734f63fced6e1d7f20225daff9410a1e58
-- No numerical certificate from that file is included or re-proved here.
import Mathlib.Tactic
import PEqualNP.Defs.SearchRUP

namespace PEqualNP.Outside.L_meta_9208

open PEqualNP.ProofComplexity PEqualNP.Search

section generic
variable {W : Type}

def Closed (G : Set (Clause W)) (U : Set (Literal W)) : Prop :=
  ∀ D ∈ G, ∀ l ∈ D, (∀ l' ∈ D, l' ≠ l → negLit l' ∈ U) → l ∈ U

def Calm (G : Set (Clause W)) (U : Set (Literal W)) : Prop :=
  ∀ D ∈ G, ∃ l ∈ D, negLit l ∉ U

def Cons (U : Set (Literal W)) : Prop := ∀ l ∈ U, negLit l ∉ U

theorem negLit_negLit (l : Literal W) : negLit (negLit l) = l := by
  simp [negLit]

theorem shield {G : Set (Clause W)} {U A : Set (Literal W)} (hC : Closed G U) (hA : A ⊆ U)
    {l : Literal W} (h : UPForces G A l) : l ∈ U := by
  induction h with
  | hyp h => exact hA h
  | unit hD hl _ ih => exact hC _ hD _ hl (fun l' hl' hne => ih l' hl' hne)

theorem not_rup {G : Set (Clause W)} {U : Set (Literal W)} {C : Clause W} (hC : Closed G U)
    (hK : Calm G U) (hA : negLit '' (↑C : Set (Literal W)) ⊆ U) : ¬ IsRUP G C := by
  rintro ⟨D, hD, hall⟩
  obtain ⟨l, hl, hn⟩ := hK D hD
  exact hn (shield hC hA (hall l hl))

theorem up_mono {G G' : Set (Clause W)} {A A' : Set (Literal W)} (hG : G ⊆ G') (hA : A ⊆ A')
    {l : Literal W} (h : UPForces G A l) : UPForces G' A' l := by
  induction h with
  | hyp h => exact UPForces.hyp (hA h)
  | unit hD hl _ ih => exact UPForces.unit (hG hD) hl (fun l' hl' hne => ih l' hl' hne)

theorem rup_mono {G G' : Set (Clause W)} {C C' : Clause W} (hG : G ⊆ G') (hC : C ⊆ C')
    (h : IsRUP G C) : IsRUP G' C' := by
  obtain ⟨D, hD, hall⟩ := h
  refine ⟨D, hG hD, fun l hl => up_mono hG ?_ (hall l hl)⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hC hx, rfl⟩

theorem rup_self {G : Set (Clause W)} {C : Clause W} (h : C ∈ G) : IsRUP G C :=
  ⟨C, h, fun l hl => UPForces.hyp ⟨l, hl, rfl⟩⟩

theorem up_dom {G G' : Set (Clause W)} (hdom : ∀ D ∈ G, ∃ D' ∈ G', D' ⊆ D) {A : Set (Literal W)}
    {l : Literal W} (h : UPForces G A l) :
    UPForces G' A l ∨ ∃ D' ∈ G', ∀ x ∈ D', UPForces G' A (negLit x) := by
  induction h with
  | hyp h => exact Or.inl (UPForces.hyp h)
  | @unit D l hD hl _ ih =>
    by_cases hconf : ∃ D' ∈ G', ∀ x ∈ D', UPForces G' A (negLit x)
    · exact Or.inr hconf
    · have hall : ∀ l' ∈ D, l' ≠ l → UPForces G' A (negLit l') := by
        intro l' hl' hne
        rcases ih l' hl' hne with h1 | h1
        · exact h1
        · exact absurd h1 hconf
      obtain ⟨D', hD', hsub⟩ := hdom D hD
      by_cases hlD : l ∈ D'
      · exact Or.inl (UPForces.unit hD' hlD (fun l' hl' hne => hall l' (hsub hl') hne))
      · exact Or.inr ⟨D', hD', fun x hx => hall x (hsub hx) (fun h => hlD (h ▸ hx))⟩

theorem rup_dom {G G' : Set (Clause W)} (hdom : ∀ D ∈ G, ∃ D' ∈ G', D' ⊆ D) {C : Clause W}
    (h : IsRUP G C) : IsRUP G' C := by
  obtain ⟨D, hD, hall⟩ := h
  by_cases hconf : ∃ D' ∈ G', ∀ x ∈ D', UPForces G' (negLit '' (↑C : Set (Literal W))) (negLit x)
  · obtain ⟨D', hD', h'⟩ := hconf
    exact ⟨D', hD', h'⟩
  · have hall' : ∀ x ∈ D, UPForces G' (negLit '' (↑C : Set (Literal W))) (negLit x) := by
      intro x hx
      rcases up_dom hdom (hall x hx) with h1 | h1
      · exact h1
      · exact absurd h1 hconf
    obtain ⟨D', hD', hsub⟩ := hdom D hD
    exact ⟨D', hD', fun x hx => hall' x (hsub hx)⟩

-- A run over a base: newest first, each clause RUP over the base and the older ones.
def RunOver (G0 : Set (Clause W)) : List (Clause W) → Prop
  | [] => True
  | C :: Cs => RunOver G0 Cs ∧ IsRUP (G0 ∪ {D | D ∈ Cs}) C

-- Robustness, semantically.
def RobS (G0 : Set (Clause W)) : ℕ → Set (Literal W) → Prop
  | 0, S => ∃ U, S ⊆ U ∧ Closed G0 U ∧ Calm G0 U ∧ Cons U
  | k+1, S => RobS G0 k S ∧ ∀ m : Literal W, RobS G0 k (S ∪ {negLit m}) ∨ RobS G0 k (S ∪ {m})

theorem robS_sound (G0 : Set (Clause W)) : ∀ (k : ℕ) (S : Set (Literal W)), RobS G0 k S →
    ∀ Cs : List (Clause W), Cs.length = k → RunOver G0 Cs →
    ∃ U, S ⊆ U ∧ Closed (G0 ∪ {D | D ∈ Cs}) U ∧ Calm (G0 ∪ {D | D ∈ Cs}) U ∧ Cons U := by
  intro k
  induction k with
  | zero =>
    intro S hS Cs hlen _
    obtain ⟨U, h1, h2, h3, h4⟩ := hS
    rw [List.length_eq_zero_iff] at hlen
    subst hlen
    refine ⟨U, h1, ?_, ?_, h4⟩
    · intro D hD; rcases hD with hD | hD
      · exact h2 D hD
      · exact absurd hD (List.not_mem_nil)
    · intro D hD; rcases hD with hD | hD
      · exact h3 D hD
      · exact absurd hD (List.not_mem_nil)
  | succ k ih =>
    intro S hS Cs hlen hrun
    obtain ⟨hS0, hSm⟩ := hS
    match Cs, hlen, hrun with
    | C :: Cs', hlen, ⟨hrun', hC⟩ =>
      have hlen' : Cs'.length = k := by simpa using hlen
      set Γ := G0 ∪ {D | D ∈ Cs'} with hΓ
      obtain ⟨U0, hU0S, hU0c, hU0k, hU0n⟩ := ih S hS0 Cs' hlen' hrun'
      let T : Set (Literal W) := {l | UPForces Γ S l}
      have hTU0 : T ⊆ U0 := fun l hl => shield hU0c hU0S hl
      have hST : S ⊆ T := fun l hl => UPForces.hyp hl
      have hTc : Closed Γ T := fun D hD l hl hrest => UPForces.unit hD hl hrest
      have hmem : ∀ D, D ∈ G0 ∪ {D | D ∈ C :: Cs'} ↔ D = C ∨ D ∈ Γ := by
        intro D
        simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_cons, hΓ]
        tauto
      by_cases hfire : ∃ m ∈ C, m ∉ T ∧ ∀ l' ∈ C, l' ≠ m → negLit l' ∈ T
      · obtain ⟨m, hmC, hmT, hrest⟩ := hfire
        rcases hSm m with ha | hb
        · exfalso
          obtain ⟨U1, hU1S, hU1c, hU1k, _⟩ := ih _ ha Cs' hlen' hrun'
          have hTU1 : T ⊆ U1 := fun l hl =>
            shield hU1c (fun x hx => hU1S (Or.inl hx)) hl
          apply not_rup hU1c hU1k _ hC
          rintro _ ⟨x, hx, rfl⟩
          by_cases hxm : x = m
          · subst hxm; exact hU1S (Or.inr rfl)
          · exact hTU1 (hrest x hx hxm)
        · obtain ⟨U2, hU2S, hU2c, hU2k, hU2n⟩ := ih _ hb Cs' hlen' hrun'
          have hmU2 : m ∈ U2 := hU2S (Or.inr rfl)
          refine ⟨U2, fun x hx => hU2S (Or.inl hx), ?_, ?_, hU2n⟩
          · intro D hD l hl hr
            rcases (hmem D).1 hD with rfl | hD'
            · by_cases hlm : l = m
              · rw [hlm]; exact hmU2
              · exact absurd (hr m hmC (Ne.symm hlm)) (hU2n m hmU2)
            · exact hU2c D hD' l hl hr
          · intro D hD
            rcases (hmem D).1 hD with rfl | hD'
            · exact ⟨m, hmC, hU2n m hmU2⟩
            · exact hU2k D hD'
      · refine ⟨T, hST, ?_, ?_, fun l hl hn => hU0n l (hTU0 hl) (hTU0 hn)⟩
        · intro D hD l hl hr
          rcases (hmem D).1 hD with rfl | hD'
          · by_contra hlT
            exact hfire ⟨l, hl, hlT, hr⟩
          · exact hTc D hD' l hl hr
        · intro D hD
          rcases (hmem D).1 hD with rfl | hD'
          · by_contra hno
            simp only [not_exists, not_and, not_not] at hno
            apply not_rup hU0c hU0k _ hC
            rintro _ ⟨x, hx, rfl⟩
            exact hTU0 (hno x hx)
          · obtain ⟨l, hl, hn⟩ := hU0k D hD'
            exact ⟨l, hl, fun h => hn (hTU0 h)⟩

end generic

-- New reusable consequences; the theorem above is prior repository work.
variable {W : Type}

theorem rob_assumptions_mono {G : Set (Clause W)} {S T : Set (Literal W)}
    (subset : S ⊆ T) : ∀ k, RobS G k T → RobS G k S := by
  intro k
  induction k generalizing S T with
  | zero =>
    rintro ⟨U, includes, closed, calm, consistent⟩
    exact ⟨U, subset.trans includes, closed, calm, consistent⟩
  | succ k ih =>
    rintro ⟨previous, branches⟩
    refine ⟨ih subset previous, fun l => ?_⟩
    have extend : ∀ l, S ∪ {l} ⊆ T ∪ {l} := fun l => Set.union_subset_union_left _ subset
    rcases branches l with negative | positive
    · exact Or.inl (ih (extend _) negative)
    · exact Or.inr (ih (extend _) positive)

theorem rob_formula_dom {strong weak : Set (Clause W)}
    (dom : ∀ D ∈ weak, ∃ E ∈ strong, E ⊆ D) :
    ∀ k S, RobS strong k S → RobS weak k S := by
  intro k
  induction k with
  | zero =>
    rintro S ⟨U, includes, closed, calm, consistent⟩
    refine ⟨U, includes, ?_, ?_, consistent⟩
    · intro D hd l hl others
      obtain ⟨E, he, subset⟩ := dom D hd
      by_cases present : l ∈ E
      · exact closed E he l present (fun k hk ne => others k (subset hk) ne)
      · obtain ⟨k, hk, not_false⟩ := calm E he
        exact False.elim (not_false (others k (subset hk) (fun eq => present (eq ▸ hk))))
    · intro D hd
      obtain ⟨E, he, subset⟩ := dom D hd
      obtain ⟨l, hl, alive⟩ := calm E he
      exact ⟨l, subset hl, alive⟩
  | succ k ih =>
    rintro S ⟨previous, branches⟩
    refine ⟨ih S previous, fun l => ?_⟩
    exact (branches l).imp (ih _) (ih _)

theorem neg_ne (l : Literal W) : negLit l ≠ l := by
  rcases l with ⟨v, b⟩
  cases b <;> simp [negLit]

theorem taut_closed_calm {G : Set (Clause W)} {U : Set (Literal W)}
    {C : Clause W} (taut : ∃ l ∈ C, negLit l ∈ C)
    (closed : Closed G U) (calm : Calm G U) (consistent : Cons U) :
    Closed (insert C G) U ∧ Calm (insert C G) U := by
  obtain ⟨l, hl, hneg⟩ := taut
  constructor
  · intro D hd m hm others
    rcases hd with rfl | old
    · by_cases eq : m = l
      · subst m
        simpa [negLit_negLit] using others (negLit l) hneg (neg_ne l)
      · have neg_in := others l hl (Ne.symm eq)
        by_cases eqn : m = negLit l
        · exact eqn ▸ neg_in
        · have pos_in : l ∈ U := by
            simpa [negLit_negLit] using others (negLit l) hneg (Ne.symm eqn)
          exact False.elim (consistent l pos_in neg_in)
    · exact closed D old m hm others
  · intro D hd
    rcases hd with rfl | old
    · by_cases hn : negLit l ∈ U
      · exact ⟨negLit l, hneg, consistent (negLit l) hn⟩
      · exact ⟨l, hl, hn⟩
    · exact calm D old

theorem rob_add_taut {G : Set (Clause W)} {C : Clause W}
    (taut : ∃ l ∈ C, negLit l ∈ C) :
    ∀ k S, RobS G k S → RobS (insert C G) k S := by
  intro k
  induction k with
  | zero =>
    rintro S ⟨U, includes, closed, calm, consistent⟩
    have extended := taut_closed_calm taut closed calm consistent
    exact ⟨U, includes, extended.1, extended.2, consistent⟩
  | succ k ih =>
    rintro S ⟨previous, branches⟩
    exact ⟨ih S previous, fun l => (branches l).imp (ih _) (ih _)⟩

theorem rob_depth_mono {G : Set (Clause W)} {S : Set (Literal W)} :
    ∀ k j, j ≤ k → RobS G k S → RobS G j S := by
  intro k
  induction k with
  | zero =>
    intro j bound h
    have equal : j = 0 := by omega
    simpa [equal] using h
  | succ k ih =>
    intro j bound h
    by_cases equal : j = k+1
    · simpa [equal] using h
    · exact ih j (by omega) h.1

theorem runOver_of_run {F : Set (Clause W)} {cs : List (Clause W)}
    (run : IsRUPRun F cs) : RunOver F cs := by
  induction run with
  | nil => trivial
  | learn _ legal ih => exact ⟨ih, legal⟩

theorem no_short_completion {F : Set (Clause W)} {k : ℕ}
    (robust : RobS F k ∅) {cs : List (Clause W)} (run : IsRUPRun F cs)
    (length : cs.length ≤ k) : ¬ IsRUP (F ∪ {D | D ∈ cs}) (∅ : Clause W) := by
  have lower := rob_depth_mono k cs.length length robust
  obtain ⟨U, _, closed, calm, _⟩ := robS_sound F cs.length ∅ lower cs rfl (runOver_of_run run)
  exact not_rup closed calm (by simp)

-- Robustness is a state-dependent progress measure, not just an initial bound.
theorem rob_learn {G : Set (Clause W)} {C : Clause W} (legal : IsRUP G C) :
    ∀ k S, RobS G (k+1) S → RobS (insert C G) k S := by
  intro k
  induction k with
  | zero =>
    intro S robust
    have run : RunOver G [C] := ⟨trivial, by simpa using legal⟩
    have result := robS_sound G 1 S robust [C] rfl run
    have db : G ∪ {D | D ∈ [C]} = insert C G := by ext D; simp [or_comm]
    rw [db] at result
    exact result
  | succ k ih =>
    intro S robust
    exact ⟨ih S robust.1, fun l => (robust.2 l).imp (ih _) (ih _)⟩

-- Discharge any redundant RUP assumptions by their UP derivations. This is
-- the generic justification for removing blockers in occupied PHP columns.
theorem up_substitute {G : Set (Clause W)} {A B : Set (Literal W)}
    (derivable : ∀ l ∈ A, UPForces G B l) {l : Literal W}
    (proof : UPForces G A l) : UPForces G B l := by
  induction proof with
  | hyp member => exact derivable _ member
  | unit member literal _ ih => exact UPForces.unit member literal ih

theorem rup_delete_redundant [DecidableEq W] {G : Set (Clause W)} {C : Clause W} {l : Literal W}
    (redundant : UPForces G (negLit '' (↑(C.erase l) : Set (Literal W))) (negLit l))
    (legal : IsRUP G C) : IsRUP G (C.erase l) := by
  classical
  obtain ⟨D, member, conflict⟩ := legal
  refine ⟨D, member, fun m hm => up_substitute ?_ (conflict m hm)⟩
  rintro _ ⟨x, hx, rfl⟩
  by_cases same : x = l
  · simpa [same] using redundant
  · exact UPForces.hyp ⟨x, Finset.mem_erase.mpr ⟨same, hx⟩, rfl⟩

theorem up_closure_consistent {G : Set (Clause W)} {A : Set (Literal W)}
    (consistent : Cons A)
    (safe : ¬ ∃ D ∈ G, ∀ l ∈ D, UPForces G A (negLit l)) :
    Cons {l | UPForces G A l} := by
  intro l positive negative
  cases positive with
  | hyp member =>
    cases negative with
    | hyp opposite => exact consistent l member opposite
    | @unit D _ hd hl others =>
      apply safe
      refine ⟨D, hd, fun m hm => ?_⟩
      by_cases eq : m = negLit l
      · simpa [eq, negLit_negLit] using (UPForces.hyp member : UPForces G A l)
      · exact others m hm eq
  | @unit D _ hd hl others =>
    apply safe
    refine ⟨D, hd, fun m hm => ?_⟩
    by_cases eq : m = l
    · simpa [eq] using negative
    · exact others m hm eq

theorem rup_remove_taut {G : Set (Clause W)} {T C : Clause W}
    (taut : ∃ l ∈ T, negLit l ∈ T)
    (normalized : ¬ ∃ l ∈ C, negLit l ∈ C)
    (legal : IsRUP (insert T G) C) : IsRUP G C := by
  by_contra not_legal
  let A : Set (Literal W) := negLit '' (↑C : Set (Literal W))
  let U : Set (Literal W) := {l | UPForces G A l}
  have includes : A ⊆ U := fun _ member => UPForces.hyp member
  have closed : Closed G U := fun D hd l hl others => UPForces.unit hd hl others
  have calm : Calm G U := by
    intro D hd
    by_contra no_alive
    simp only [not_exists, not_and, not_not] at no_alive
    exact not_legal ⟨D, hd, no_alive⟩
  have ac : Cons A := by
    rintro l ⟨x, hx, rfl⟩ ⟨y, hy, eq⟩
    apply normalized
    refine ⟨x, hx, ?_⟩
    have same : y = negLit x := by
      have := congrArg negLit eq
      simpa only [negLit_negLit] using this
    simpa [same] using hy
  have uc : Cons U := up_closure_consistent ac not_legal
  have extended := taut_closed_calm taut closed calm uc
  exact not_rup extended.1 extended.2 includes legal

theorem php_pin_excludes {m n : ℕ} {G : Set (Clause (Fin m × Fin n))}
    {A : Set (Literal (Fin m × Fin n))} (base : PHP m n ⊆ G)
    {i r : Fin m} {h : Fin n} (different : i ≠ r)
    (pin : UPForces G A ((i,h),true)) : UPForces G A ((r,h),false) := by
  have member : {((i,h),false), ((r,h),false)} ∈ G :=
    base (Or.inr ⟨i, r, h, different, rfl⟩)
  refine UPForces.unit member (by simp) ?_
  intro l hl ne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · simpa [negLit] using pin
  · exact False.elim (ne rfl)

theorem php_delete_occupied_blocker {m n : ℕ} {G : Set (Clause (Fin m × Fin n))}
    {C : Clause (Fin m × Fin n)} (base : PHP m n ⊆ G)
    {i r : Fin m} {h : Fin n} (different : i ≠ r)
    (pin : ((i,h),false) ∈ C) (legal : IsRUP G C) :
    IsRUP G (C.erase ((r,h),true)) := by
  apply rup_delete_redundant (l := ((r,h),true)) _ legal
  have assumes : UPForces G
      (negLit '' (↑(C.erase ((r,h),true)) : Set (Literal (Fin m × Fin n))))
      ((i,h),true) := by
    apply UPForces.hyp
    exact ⟨((i,h),false), by simpa using pin, by simp [negLit]⟩
  simpa [negLit] using php_pin_excludes base different assumes

theorem php_one_free_hole_conflict {m n : ℕ} {G : Set (Clause (Fin m × Fin n))}
    {A : Set (Literal (Fin m × Fin n))} (base : PHP m n ⊆ G)
    (a b : Fin m) (j : Fin n) (different : a ≠ b)
    (blocked : ∀ h, h ≠ j →
      UPForces G A ((a,h),false) ∧ UPForces G A ((b,h),false)) :
    ∃ D ∈ G, ∀ l ∈ D, UPForces G A (negLit l) := by
  have row_force (p : Fin m)
      (rest : ∀ h, h ≠ j → UPForces G A ((p,h),false)) :
      UPForces G A ((p,j),true) := by
    refine UPForces.unit
      (base (Or.inl ⟨p, rfl⟩)) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) ?_
    intro l hl ne
    obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hl
    have different_h : h ≠ j := fun eq => ne (by rw [eq])
    simpa [negLit] using rest h different_h
  have pa := row_force a (fun h ne => (blocked h ne).1)
  have pb := row_force b (fun h ne => (blocked h ne).2)
  refine ⟨{((a,j),false), ((b,j),false)}, base (Or.inr ⟨a,b,j,different,rfl⟩), ?_⟩
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · simpa [negLit] using pa
  · simpa [negLit] using pb

-- Equivariance closes one of audit M2's generic obligations. Concrete grid
-- orbit witnesses and kernel evaluation of the numerical DAG remain separate.
namespace Renaming

variable {Z : Type}

def literal (e : W ≃ Z) : Literal W ≃ Literal Z :=
  Equiv.prodCongr e (Equiv.refl Bool)

def clause (e : W ≃ Z) (C : Clause W) : Clause Z := C.map (literal e).toEmbedding

def formula (e : W ≃ Z) (G : Set (Clause W)) : Set (Clause Z) := clause e '' G

def assumptions (e : W ≃ Z) (A : Set (Literal W)) : Set (Literal Z) := literal e '' A

@[simp] theorem literal_neg (e : W ≃ Z) (l : Literal W) :
    literal e (negLit l) = negLit (literal e l) := by rfl

@[simp] theorem mem_assumptions (e : W ≃ Z) (A : Set (Literal W)) (l : Literal W) :
    literal e l ∈ assumptions e A ↔ l ∈ A := by
  simp [assumptions]

@[simp] theorem mem_clause (e : W ≃ Z) (C : Clause W) (l : Literal W) :
    literal e l ∈ clause e C ↔ l ∈ C := by
  simp [clause]

theorem closed (e : W ≃ Z) {G : Set (Clause W)} {U : Set (Literal W)}
    (old : Closed G U) : Closed (formula e G) (assumptions e U) := by
  rintro _ ⟨D, hd, rfl⟩ l hl others
  obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hl
  apply (mem_assumptions e U m).2
  apply old D hd m hm
  intro k hk ne
  apply (mem_assumptions e U (negLit k)).1
  rw [literal_neg]
  exact others (literal e k) ((mem_clause e D k).2 hk)
    (fun eq => ne ((literal e).injective eq))

theorem calm (e : W ≃ Z) {G : Set (Clause W)} {U : Set (Literal W)}
    (old : Calm G U) : Calm (formula e G) (assumptions e U) := by
  rintro _ ⟨D, hd, rfl⟩
  obtain ⟨l, hl, safe⟩ := old D hd
  refine ⟨literal e l, (mem_clause e D l).2 hl, ?_⟩
  simpa only [← literal_neg, mem_assumptions] using safe

theorem consistent (e : W ≃ Z) {U : Set (Literal W)} (old : Cons U) :
    Cons (assumptions e U) := by
  rintro _ ⟨l, hl, rfl⟩ negative
  apply old l hl
  apply (mem_assumptions e U (negLit l)).1
  simpa only [literal_neg] using negative

@[simp] theorem assumptions_union_singleton (e : W ≃ Z) (A : Set (Literal W))
    (l : Literal W) : assumptions e (A ∪ {l}) = assumptions e A ∪ {literal e l} := by
  simp [assumptions, Set.image_union]

theorem rob (e : W ≃ Z) (G : Set (Clause W)) :
    ∀ k A, RobS G k A → RobS (formula e G) k (assumptions e A) := by
  intro k
  induction k with
  | zero =>
    rintro A ⟨U, includes, hc, hk, hn⟩
    exact ⟨assumptions e U, Set.image_mono includes, closed e hc, calm e hk, consistent e hn⟩
  | succ k ih =>
    intro A robust
    refine ⟨ih A robust.1, ?_⟩
    intro l
    obtain ⟨m, rfl⟩ := (literal e).surjective l
    rcases robust.2 m with negative | positive
    · exact Or.inl (by simpa only [assumptions_union_singleton, literal_neg] using ih _ negative)
    · exact Or.inr (by simpa only [assumptions_union_singleton] using ih _ positive)

theorem grid_row {m n : ℕ} (ep : Equiv.Perm (Fin m)) (eh : Equiv.Perm (Fin n))
    (i : Fin m) :
    clause (Equiv.prodCongr ep eh) (Finset.univ.image (fun j : Fin n => ((i,j),true))) =
      Finset.univ.image (fun j : Fin n => ((ep i,j),true)) := by
  ext l
  constructor
  · intro member
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp member
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨eh j, Finset.mem_univ _, rfl⟩
  · intro member
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp member
    refine Finset.mem_map.mpr ⟨((i,eh.symm j),true), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨eh.symm j, Finset.mem_univ _, rfl⟩
    · simp [literal]

theorem grid_collision {m n : ℕ} (ep : Equiv.Perm (Fin m)) (eh : Equiv.Perm (Fin n))
    (i r : Fin m) (j : Fin n) :
    clause (Equiv.prodCongr ep eh) {((i,j),false),((r,j),false)} =
      {((ep i,eh j),false),((ep r,eh j),false)} := by
  simp [clause, literal]

theorem formula_php {m n : ℕ} (ep : Equiv.Perm (Fin m)) (eh : Equiv.Perm (Fin n)) :
    formula (Equiv.prodCongr ep eh) (PHP m n) = PHP m n := by
  ext C
  constructor
  · rintro ⟨D, member, rfl⟩
    rcases member with ⟨i,rfl⟩ | ⟨i,r,j,ne,rfl⟩
    · exact Or.inl ⟨ep i, grid_row ep eh i⟩
    · exact Or.inr ⟨ep i,ep r,eh j,fun eq => ne (ep.injective eq),grid_collision ep eh i r j⟩
  · intro member
    rcases member with ⟨i,rfl⟩ | ⟨i,r,j,ne,rfl⟩
    · refine ⟨Finset.univ.image (fun h : Fin n => ((ep.symm i,h),true)),
        Or.inl ⟨ep.symm i,rfl⟩, ?_⟩
      simpa using grid_row ep eh (ep.symm i)
    · refine ⟨{((ep.symm i,eh.symm j),false),((ep.symm r,eh.symm j),false)},
        Or.inr ⟨ep.symm i,ep.symm r,eh.symm j,fun eq => ne (ep.symm.injective eq),rfl⟩, ?_⟩
      simpa using grid_collision ep eh (ep.symm i) (ep.symm r) (eh.symm j)

theorem rob_php {m n k : ℕ} (ep : Equiv.Perm (Fin m)) (eh : Equiv.Perm (Fin n))
    {A : Set (Literal (Fin m × Fin n))} (proof : RobS (PHP m n) k A) :
    RobS (PHP m n) k (assumptions (Equiv.prodCongr ep eh) A) := by
  simpa only [formula_php] using rob (Equiv.prodCongr ep eh) (PHP m n) k A proof

theorem rob_php_insert {m n k : ℕ} (ep : Equiv.Perm (Fin m)) (eh : Equiv.Perm (Fin n))
    {C : Clause (Fin m × Fin n)} {A : Set (Literal (Fin m × Fin n))}
    (proof : RobS (insert C (PHP m n)) k A) :
    RobS (insert (clause (Equiv.prodCongr ep eh) C) (PHP m n)) k
      (assumptions (Equiv.prodCongr ep eh) A) := by
  have image_insert : formula (Equiv.prodCongr ep eh) (insert C (PHP m n)) =
      insert (clause (Equiv.prodCongr ep eh) C) (PHP m n) := by
    rw [formula, Set.image_insert_eq]
    rw [← formula, formula_php]
  simpa only [image_insert] using rob (Equiv.prodCongr ep eh) (insert C (PHP m n)) k A proof

end Renaming

-- A reusable semantic DAG-certificate rule. Numerical encodings and symmetry
-- transport remain separate obligations; no untrusted evaluator is invoked.
theorem rob_of_dag {I : Type} {G : Set (Clause W)} (rank : I → ℕ)
    (assumptions : I → Set (Literal W))
    (stable : ∀ i, RobS G 0 (assumptions i))
    (previous : ∀ i k, rank i = k+1 →
      ∃ j, rank j = k ∧ assumptions i ⊆ assumptions j)
    (branches : ∀ i k, rank i = k+1 → ∀ l : Literal W,
      ∃ j, rank j = k ∧
        (assumptions i ∪ {negLit l} ⊆ assumptions j ∨
         assumptions i ∪ {l} ⊆ assumptions j)) :
    ∀ i, RobS G (rank i) (assumptions i) := by
  have all : ∀ k i, rank i = k → RobS G k (assumptions i) := by
    intro k
    induction k with
    | zero => intro i _; exact stable i
    | succ k ih =>
      intro i eq
      obtain ⟨j, rj, subset⟩ := previous i k eq
      refine ⟨rob_assumptions_mono subset k (ih j rj), fun l => ?_⟩
      obtain ⟨j, rj, negative | positive⟩ := branches i k eq l
      · exact Or.inl (rob_assumptions_mono negative k (ih j rj))
      · exact Or.inr (rob_assumptions_mono positive k (ih j rj))
  exact fun i => all (rank i) i rfl

end PEqualNP.Outside.L_meta_9208

#print axioms PEqualNP.Outside.L_meta_9208.robS_sound
#print axioms PEqualNP.Outside.L_meta_9208.rob_formula_dom
#print axioms PEqualNP.Outside.L_meta_9208.rob_add_taut
#print axioms PEqualNP.Outside.L_meta_9208.no_short_completion
#print axioms PEqualNP.Outside.L_meta_9208.rob_learn
#print axioms PEqualNP.Outside.L_meta_9208.rup_delete_redundant
#print axioms PEqualNP.Outside.L_meta_9208.rob_of_dag
#print axioms PEqualNP.Outside.L_meta_9208.rup_remove_taut
#print axioms PEqualNP.Outside.L_meta_9208.php_delete_occupied_blocker
#print axioms PEqualNP.Outside.L_meta_9208.php_one_free_hole_conflict
#print axioms PEqualNP.Outside.L_meta_9208.Renaming.rob
#print axioms PEqualNP.Outside.L_meta_9208.Renaming.rob_php_insert
