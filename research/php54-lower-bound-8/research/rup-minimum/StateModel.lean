import PEqualNP.Defs.SearchRUP
import Mathlib.Tactic

namespace RUPResearch

open PEqualNP.ProofComplexity PEqualNP.Search

variable {V : Type}

def database (F : Set (Clause V)) (history : List (Clause V)) : Set (Clause V) :=
  F ∪ {C | C ∈ history}

-- Reverse chronological labels, matching the repository's list convention.
-- State sets forget history order; labels retain the path and its cost.
inductive Path (F : Set (Clause V)) : List (Clause V) → Set (Clause V) → Prop
  | start : Path F [] F
  | step {history : List (Clause V)} {S : Set (Clause V)} {C : Clause V} :
      Path F history S → IsRUP S C → Path F (C :: history) (insert C S)

theorem database_cons (F : Set (Clause V)) (C : Clause V) (history : List (Clause V)) :
    database F (C :: history) = insert C (database F history) := by
  ext D
  simp only [database, Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff]
  tauto

theorem path_database {F : Set (Clause V)} {history : List (Clause V)}
    {S : Set (Clause V)} (h : Path F history S) : S = database F history := by
  induction h with
  | start => simp [database]
  | step _ _ ih => rw [ih, database_cons]

theorem run_to_path {F : Set (Clause V)} {history : List (Clause V)}
    (h : IsRUPRun F history) : Path F history (database F history) := by
  induction h with
  | nil => simpa [database] using (Path.start (F := F))
  | learn _ legal ih =>
      rw [database_cons]
      exact Path.step ih legal

theorem path_to_run {F : Set (Clause V)} {history : List (Clause V)}
    {S : Set (Clause V)} (h : Path F history S) : IsRUPRun F history := by
  induction h with
  | start => exact IsRUPRun.nil
  | step previous legal ih =>
      rw [path_database previous] at legal
      exact IsRUPRun.learn ih legal

theorem run_iff_path {F : Set (Clause V)} {history : List (Clause V)} :
    IsRUPRun F history ↔ Path F history (database F history) :=
  ⟨run_to_path, path_to_run⟩

-- The initial-empty exception matters: otherwise a terminal initial state has
-- path cost zero while a refutation list containing empty still costs one.
theorem bounded_refutation_iff_path {F : Set (Clause V)} (initial : ∅ ∉ F) (k : ℕ) :
    (∃ history, IsRUPRun F history ∧ (∅ : Clause V) ∈ history ∧ history.length ≤ k) ↔
    (∃ history S, Path F history S ∧ (∅ : Clause V) ∈ S ∧ history.length ≤ k) := by
  constructor
  · rintro ⟨history, run, terminal, bound⟩
    exact ⟨history, database F history, run_to_path run, Or.inr terminal, bound⟩
  · rintro ⟨history, S, path, terminal, bound⟩
    rw [path_database path] at terminal
    rcases terminal with original | learned
    · exact False.elim (initial original)
    · exact ⟨history, path_to_run path, learned, bound⟩

theorem up_mono {Γ Δ : Set (Clause V)} {A B : Set (Literal V)}
    (clauses : Γ ⊆ Δ) (assumptions : A ⊆ B) {l : Literal V}
    (h : UPForces Γ A l) : UPForces Δ B l := by
  induction h with
  | hyp member => exact UPForces.hyp (assumptions member)
  | unit member literal _ ih => exact UPForces.unit (clauses member) literal ih

theorem rup_mono {Γ Δ : Set (Clause V)} (clauses : Γ ⊆ Δ) {C : Clause V}
    (h : IsRUP Γ C) : IsRUP Δ C := by
  obtain ⟨D, member, falsified⟩ := h
  exact ⟨D, clauses member, fun l hl => up_mono clauses (fun _ h => h) (falsified l hl)⟩

theorem run_mono {F G : Set (Clause V)} (clauses : F ⊆ G)
    {history : List (Clause V)} (h : IsRUPRun F history) : IsRUPRun G history := by
  induction h with
  | nil => exact IsRUPRun.nil
  | learn _ legal ih =>
      apply IsRUPRun.learn ih
      apply rup_mono (h := legal)
      intro D hd
      exact hd.elim (fun hf => Or.inl (clauses hf)) Or.inr

-- The entire suffix is reusable, not only the currently legal transitions.
-- Hence a superset state reached at no greater cost dominates a subset state.
theorem continuation_mono {S T U : Set (Clause V)} (includes : S ⊆ T)
    {history : List (Clause V)} (path : Path S history U) (terminal : ∅ ∈ U) :
    Path T history (database T history) ∧ (∅ : Clause V) ∈ database T history := by
  constructor
  · exact run_to_path (run_mono includes (path_to_run path))
  · rw [path_database path] at terminal
    exact terminal.elim (fun h => Or.inl (includes h)) Or.inr

theorem rup_clause_weaken {Γ : Set (Clause V)} {C D : Clause V}
    (subset : C ⊆ D) (h : IsRUP Γ C) : IsRUP Γ D := by
  obtain ⟨E, member, forced⟩ := h
  refine ⟨E, member, fun l hl => up_mono (fun _ h => h) ?_ (forced l hl)⟩
  rintro x ⟨y, hy, rfl⟩
  exact ⟨y, subset hy, rfl⟩

def Wide (Γ : Set (Clause V)) : Prop :=
  ∀ D ∈ Γ, ∃ a ∈ D, ∃ b ∈ D, a ≠ b

theorem no_forcing_without_units {Γ : Set (Clause V)} (wide : Wide Γ)
    {l : Literal V} (h : UPForces Γ ∅ l) : False := by
  induction h with
  | hyp member => exact member
  | @unit D l member _ _ ih =>
      obtain ⟨a, ha, b, hb, hab⟩ := wide D member
      by_cases equal : a = l
      · exact ih b hb (fun h => hab (equal.trans h.symm))
      · exact ih a ha equal

theorem empty_not_rup_without_units {Γ : Set (Clause V)} (wide : Wide Γ) :
    ¬ IsRUP Γ (∅ : Clause V) := by
  rintro ⟨D, member, forced⟩
  obtain ⟨a, ha, _, _, _⟩ := wide D member
  apply no_forcing_without_units wide
  simpa using forced a ha

-- A reusable negative certificate: a literal set closed under every UP rule
-- and containing the assumptions, but falsifying no existing clause.
def UPClosed (Γ : Set (Clause V)) (U : Set (Literal V)) : Prop :=
  ∀ D ∈ Γ, ∀ l ∈ D, (∀ other ∈ D, other ≠ l → negLit other ∈ U) → l ∈ U

theorem up_subset_closed {Γ : Set (Clause V)} {A U : Set (Literal V)}
    (initial : A ⊆ U) (closed : UPClosed Γ U) {l : Literal V}
    (h : UPForces Γ A l) : l ∈ U := by
  induction h with
  | hyp member => exact initial member
  | unit member literal _ ih => exact closed _ member _ literal ih

theorem not_rup_of_closed {Γ : Set (Clause V)} {C : Clause V} {U : Set (Literal V)}
    (initial : negLit '' (↑C : Set (Literal V)) ⊆ U) (closed : UPClosed Γ U)
    (safe : ∀ D ∈ Γ, ∃ l ∈ D, negLit l ∉ U) : ¬ IsRUP Γ C := by
  rintro ⟨D, member, forced⟩
  obtain ⟨l, hl, absent⟩ := safe D member
  exact absent (up_subset_closed initial closed (forced l hl))

def Conflict (Γ : Set (Clause V)) (A : Set (Literal V)) : Prop :=
  ∃ D ∈ Γ, ∀ l ∈ D, UPForces Γ A (negLit l)

-- Every old clause has a subclause in the stronger database.
def Subsumes (strong weak : Set (Clause V)) : Prop :=
  ∀ D ∈ weak, ∃ E ∈ strong, E ⊆ D

theorem up_of_subsumes_no_conflict {Γ Δ : Set (Clause V)} {A : Set (Literal V)}
    (stronger : Subsumes Δ Γ) (safe : ¬ Conflict Δ A) {l : Literal V}
    (h : UPForces Γ A l) : UPForces Δ A l := by
  induction h with
  | hyp member => exact UPForces.hyp member
  | @unit D l member literal _ ih =>
      obtain ⟨E, hE, subset⟩ := stronger D member
      by_cases present : l ∈ E
      · exact UPForces.unit hE present (fun other ho hn => ih other (subset ho) hn)
      · apply False.elim
        apply safe
        refine ⟨E, hE, fun other ho => ih other (subset ho) ?_⟩
        intro equal
        exact present (equal ▸ ho)

theorem conflict_of_subsumes {Γ Δ : Set (Clause V)} {A : Set (Literal V)}
    (stronger : Subsumes Δ Γ) (h : Conflict Γ A) : Conflict Δ A := by
  classical
  by_cases already : Conflict Δ A
  · exact already
  · obtain ⟨D, hD, forced⟩ := h
    obtain ⟨E, hE, subset⟩ := stronger D hD
    exact ⟨E, hE, fun l hl => up_of_subsumes_no_conflict stronger already
      (forced l (subset hl))⟩

theorem rup_of_subsumes {Γ Δ : Set (Clause V)} {C : Clause V}
    (stronger : Subsumes Δ Γ) (h : IsRUP Γ C) : IsRUP Δ C :=
  conflict_of_subsumes stronger h

theorem subsumes_common_extension {Γ Δ E : Set (Clause V)}
    (stronger : Subsumes Δ Γ) : Subsumes (Δ ∪ E) (Γ ∪ E) := by
  intro D member
  rcases member with old | added
  · obtain ⟨C, hc, subset⟩ := stronger D old
    exact ⟨C, Or.inl hc, subset⟩
  · exact ⟨D, Or.inr added, fun _ h => h⟩

theorem run_of_subsumes {F G : Set (Clause V)} (stronger : Subsumes G F)
    {history : List (Clause V)} (h : IsRUPRun F history) : IsRUPRun G history := by
  induction h with
  | nil => exact IsRUPRun.nil
  | learn _ legal ih =>
      exact IsRUPRun.learn ih (rup_of_subsumes (subsumes_common_extension stronger) legal)

theorem learn_existing_is_loop {S : Set (Clause V)} {C : Clause V} (h : C ∈ S) :
    insert C S = S := Set.insert_eq_of_mem h

theorem fresh_step_increases_card [DecidableEq V] (S : Finset (Clause V))
    (C : Clause V) (h : C ∉ S) : S.card < (insert C S).card := by
  simp [Finset.card_insert_of_notMem h]

namespace Restriction

variable [DecidableEq V]

theorem neg_neg (l : Literal V) : negLit (negLit l) = l := by simp [negLit]

-- Fixed literals are those made true by a consistent partial assignment.
def Consistent (fixed : Set (Literal V)) : Prop :=
  ∀ l ∈ fixed, negLit l ∉ fixed

def Live (fixed : Set (Literal V)) (l : Literal V) : Prop :=
  l ∉ fixed ∧ negLit l ∉ fixed

def Hit (fixed : Set (Literal V)) (C : Clause V) : Prop := ∃ l ∈ C, l ∈ fixed

noncomputable def reduce (fixed : Set (Literal V)) (C : Clause V) : Clause V := by
  classical
  exact C.filter (Live fixed)

def project (fixed : Set (Literal V)) (Γ : Set (Clause V)) : Set (Clause V) :=
  {D | ∃ C ∈ Γ, ¬ Hit fixed C ∧ reduce fixed C = D}

def lift (fixed U : Set (Literal V)) : Set (Literal V) :=
  {l | l ∈ fixed ∨ (Live fixed l ∧ l ∈ U)}

theorem mem_reduce {fixed : Set (Literal V)} {C : Clause V} {l : Literal V} :
    l ∈ reduce fixed C ↔ l ∈ C ∧ Live fixed l := by
  classical
  simp [reduce]

theorem live_neg (fixed : Set (Literal V)) (l : Literal V) :
    Live fixed (negLit l) ↔ Live fixed l := by simp [Live, neg_neg, and_comm]

theorem live_lift {fixed U : Set (Literal V)} {l : Literal V} (live : Live fixed l) :
    l ∈ lift fixed U ↔ l ∈ U := by simp [lift, live, live.1]

theorem fixed_not_lift_neg {fixed U : Set (Literal V)} (consistent : Consistent fixed)
    {l : Literal V} (truth : l ∈ fixed) : negLit l ∉ lift fixed U := by
  rintro (falsehood | ⟨live, _⟩)
  · exact consistent l truth falsehood
  · exact live.2 (by simpa [neg_neg] using truth)

theorem lift_safe {fixed U : Set (Literal V)} {Γ : Set (Clause V)}
    (consistent : Consistent fixed)
    (safe : ∀ D ∈ project fixed Γ, ∃ l ∈ D, negLit l ∉ U) :
    ∀ C ∈ Γ, ∃ l ∈ C, negLit l ∉ lift fixed U := by
  classical
  intro C member
  by_cases hit : Hit fixed C
  · obtain ⟨l, hl, truth⟩ := hit
    exact ⟨l, hl, fixed_not_lift_neg consistent truth⟩
  · obtain ⟨l, hl, absent⟩ := safe (reduce fixed C) ⟨C, member, hit, rfl⟩
    obtain ⟨hlC, live⟩ := mem_reduce.mp hl
    exact ⟨l, hlC, fun h => absent ((live_lift ((live_neg fixed l).mpr live)).mp h)⟩

theorem lift_closed {fixed U : Set (Literal V)} {Γ : Set (Clause V)}
    (consistent : Consistent fixed) (closed : UPClosed (project fixed Γ) U)
    (safe : ∀ D ∈ project fixed Γ, ∃ l ∈ D, negLit l ∉ U) :
    UPClosed Γ (lift fixed U) := by
  classical
  intro C member l hl premises
  by_cases hit : Hit fixed C
  · obtain ⟨k, hk, truth⟩ := hit
    by_cases equal : k = l
    · exact Or.inl (equal ▸ truth)
    · exact False.elim (fixed_not_lift_neg consistent truth (premises k hk equal))
  · have projected : reduce fixed C ∈ project fixed Γ := ⟨C, member, hit, rfl⟩
    by_cases live : Live fixed l
    · apply (live_lift live).mpr
      apply closed _ projected l (mem_reduce.mpr ⟨hl, live⟩)
      intro k hk different
      obtain ⟨hkC, hkLive⟩ := mem_reduce.mp hk
      exact (live_lift ((live_neg fixed k).mpr hkLive)).mp (premises k hkC different)
    · obtain ⟨k, hk, absent⟩ := safe _ projected
      obtain ⟨hkC, hkLive⟩ := mem_reduce.mp hk
      have different : k ≠ l := fun equal => live (equal ▸ hkLive)
      exact False.elim (absent ((live_lift ((live_neg fixed k).mpr hkLive)).mp
        (premises k hkC different)))

-- Exact repository RUP, including tautological candidates and the requirement
-- that conflict falsifies an existing clause. No appeal to ordinary SAT semantics.
theorem rup_project {fixed : Set (Literal V)} (consistent : Consistent fixed)
    {Γ : Set (Clause V)} {C : Clause V} (legal : IsRUP Γ C) (miss : ¬ Hit fixed C) :
    IsRUP (project fixed Γ) (reduce fixed C) := by
  classical
  by_contra impossible
  let A : Set (Literal V) := negLit '' (↑(reduce fixed C) : Set (Literal V))
  let U : Set (Literal V) := {l | UPForces (project fixed Γ) A l}
  have closed : UPClosed (project fixed Γ) U := by
    intro D member l hl premises
    exact UPForces.unit member hl premises
  have safe : ∀ D ∈ project fixed Γ, ∃ l ∈ D, negLit l ∉ U := by
    intro D member
    by_contra bad
    push Not at bad
    exact impossible ⟨D, member, bad⟩
  apply not_rup_of_closed (closed := lift_closed consistent closed safe)
    (safe := lift_safe consistent safe) ?_ legal
  rintro _ ⟨l, hl, rfl⟩
  by_cases falsehood : negLit l ∈ fixed
  · exact Or.inl falsehood
  · have live : Live fixed l := ⟨fun truth => miss ⟨l, hl, truth⟩, falsehood⟩
    refine Or.inr ⟨(live_neg fixed l).mpr live, ?_⟩
    exact UPForces.hyp ⟨l, mem_reduce.mpr ⟨hl, live⟩, rfl⟩

theorem reduce_empty (fixed : Set (Literal V)) : reduce fixed (∅ : Clause V) = ∅ := by
  classical
  simp [reduce]

theorem empty_projects {fixed : Set (Literal V)} {Γ : Set (Clause V)} (h : ∅ ∈ Γ) :
    (∅ : Clause V) ∈ project fixed Γ :=
  ⟨∅, h, by simp [Hit], reduce_empty fixed⟩

theorem project_insert_hit {fixed : Set (Literal V)} {Γ : Set (Clause V)}
    {C : Clause V} (hit : Hit fixed C) : project fixed (insert C Γ) = project fixed Γ := by
  ext D
  constructor
  · rintro ⟨E, (equal | member), miss, reduceE⟩
    · exact False.elim (miss (equal ▸ hit))
    · exact ⟨E, member, miss, reduceE⟩
  · rintro ⟨E, member, miss, reduceE⟩
    exact ⟨E, Or.inr member, miss, reduceE⟩

theorem project_insert_miss {fixed : Set (Literal V)} {Γ : Set (Clause V)}
    {C : Clause V} (miss : ¬ Hit fixed C) :
    project fixed (insert C Γ) = insert (reduce fixed C) (project fixed Γ) := by
  ext D
  constructor
  · rintro ⟨E, (equal | member), nohit, reduced⟩
    · subst E
      exact Or.inl reduced.symm
    · exact Or.inr ⟨E, member, nohit, reduced⟩
  · rintro (equal | ⟨E, member, nohit, reduced⟩)
    · exact ⟨C, Or.inl rfl, miss, equal.symm⟩
    · exact ⟨E, Or.inr member, nohit, reduced⟩

noncomputable def history (fixed : Set (Literal V)) : List (Clause V) → List (Clause V)
  | [] => []
  | C :: cs => by
      classical
      exact if Hit fixed C then history fixed cs else reduce fixed C :: history fixed cs

theorem path_project {fixed : Set (Literal V)} (consistent : Consistent fixed)
    {F S : Set (Clause V)} {cs : List (Clause V)} (path : Path F cs S) :
    Path (project fixed F) (history fixed cs) (project fixed S) := by
  classical
  induction path with
  | start => exact Path.start
  | @step cs S C previous legal ih =>
    by_cases hit : Hit fixed C
    · simpa [history, hit, project_insert_hit hit] using ih
    · simpa [history, hit, project_insert_miss hit] using
        (Path.step ih (rup_project consistent legal hit))

theorem history_length_le (fixed : Set (Literal V)) (cs : List (Clause V)) :
    (history fixed cs).length ≤ cs.length := by
  classical
  induction cs with
  | nil => simp [history]
  | cons C cs ih =>
    by_cases hit : Hit fixed C <;> simp [history, hit] <;> omega

-- Explicit terminal-state distance convention: an already terminal state costs zero.
def Within (S : Set (Clause V)) (k : ℕ) : Prop :=
  ∃ cs T, Path S cs T ∧ (∅ : Clause V) ∈ T ∧ cs.length ≤ k

theorem within_project {fixed : Set (Literal V)} (consistent : Consistent fixed)
    {S : Set (Clause V)} {k : ℕ} (h : Within S k) : Within (project fixed S) k := by
  obtain ⟨cs, T, path, terminal, bound⟩ := h
  exact ⟨history fixed cs, project fixed T, path_project consistent path,
    empty_projects terminal, (history_length_le fixed cs).trans bound⟩

theorem lower_bound_lift {fixed : Set (Literal V)} (consistent : Consistent fixed)
    {S : Set (Clause V)} {k : ℕ} (bound : ¬ Within (project fixed S) k) : ¬ Within S k :=
  fun h => bound (within_project consistent h)

noncomputable def hits (fixed : Set (Literal V)) (cs : List (Clause V)) : ℕ := by
  classical
  exact cs.countP (fun C => decide (Hit fixed C))

theorem history_length_add_hits (fixed : Set (Literal V)) (cs : List (Clause V)) :
    (history fixed cs).length + hits fixed cs = cs.length := by
  classical
  induction cs with
  | nil => simp [history, hits]
  | cons C cs ih =>
    by_cases hit : Hit fixed C <;>
      simp [history, hits, List.countP_cons, hit] at * <;> omega

-- The restricted continuation consumes precisely the steps not satisfied by
-- the restriction. This strengthens the cost-nonincreasing simulation.
theorem path_accounting {fixed : Set (Literal V)} (consistent : Consistent fixed)
    {S T : Set (Clause V)} {cs : List (Clause V)} (path : Path S cs T)
    (terminal : ∅ ∈ T) (b : ℕ)
    (bound : ∀ k, Within (project fixed S) k → b ≤ k) :
    b + hits fixed cs ≤ cs.length := by
  have projected : Within (project fixed S) (history fixed cs).length :=
    ⟨history fixed cs, project fixed T, path_project consistent path,
      empty_projects terminal, le_rfl⟩
  have lower := bound _ projected
  have count := history_length_add_hits fixed cs
  omega

theorem path_append {S T U : Set (Clause V)} {first rest : List (Clause V)}
    (earlier : Path S first T) (suffix : Path T rest U) : Path S (rest ++ first) U := by
  induction suffix with
  | start => exact earlier
  | step _ legal ih => exact Path.step ih legal

-- A prefix's resource inequality remains valid with a dynamic certified
-- remaining-distance bound, rather than resetting to the original PHP bound.
theorem prefix_dynamic_accounting {fixed : Set (Literal V)} (consistent : Consistent fixed)
    {F S : Set (Clause V)} {cs : List (Clause V)} (earlier : Path F cs S)
    {r b : ℕ} (suffix : Within (project fixed S) r)
    (initial_bound : ∀ k, Within (project fixed F) k → b ≤ k) :
    b + hits fixed cs ≤ cs.length + r := by
  obtain ⟨rest, T, path, terminal, length⟩ := suffix
  have composite := path_append (path_project consistent earlier) path
  have lower := initial_bound (rest.length + (history fixed cs).length)
    ⟨rest ++ history fixed cs, T, composite, terminal, by simp⟩
  have count := history_length_add_hits fixed cs
  omega

-- If each abstraction's potential can fall by at most its projected step cost,
-- the maximum is a consistent concrete potential. Satisfied clauses cost zero.
theorem max_potential_step {Q : Type} [Fintype Q] [Nonempty Q]
    (before after : Q → ℕ) (cost : Q → ℕ)
    (cost_le : ∀ q, cost q ≤ 1)
    (step : ∀ q, before q ≤ after q + cost q) :
    (Finset.univ.sup before) ≤ (Finset.univ.sup after) + 1 := by
  apply Finset.sup_le
  intro q _
  have upper : after q ≤ Finset.univ.sup after := Finset.le_sup (Finset.mem_univ q)
  have := step q
  have := cost_le q
  omega

-- Fixed scalar weights applied to ordinary pattern distances cannot outperform
-- max IF their total budget is <=1. Charging every surviving projected step
-- forces that budget because empty survives all restrictions. Charging only
-- actual decreases is stronger: see Potential.covering_restriction_bound.
theorem fixed_weight_bound {Q : Type} [Fintype Q]
    (w d : Q → ℝ) (M : ℝ) (nonnegative : ∀ q, 0 ≤ w q)
    (budget : ∑ q, w q ≤ 1) (bounded : ∀ q, d q ≤ M) (nonnegativeM : 0 ≤ M) :
    (∑ q, w q * d q) ≤ M := by
  calc
    (∑ q, w q * d q) ≤ ∑ q, w q * M :=
      Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_left (bounded q) (nonnegative q))
    _ = (∑ q, w q) * M := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right budget nonnegativeM
    _ = M := one_mul M

end Restriction

-- Variable identification is a forward simulation, even without injectivity.
-- After restriction this allows a compact variable type for the surviving grid.
namespace VariableMap

variable {W : Type}

def literal (f : V → W) (l : Literal V) : Literal W := (f l.1, l.2)

noncomputable def clause (f : V → W) (C : Clause V) : Clause W := by
  classical
  exact C.image (literal f)

noncomputable def state (f : V → W) (S : Set (Clause V)) : Set (Clause W) := clause f '' S

@[simp] theorem literal_neg (f : V → W) (l : Literal V) :
    literal f (negLit l) = negLit (literal f l) := rfl

@[simp] theorem mem_clause (f : V → W) (C : Clause V) (l : Literal W) :
    l ∈ clause f C ↔ ∃ k ∈ C, literal f k = l := by
  classical
  simp [clause]

theorem up_map (f : V → W) {S : Set (Clause V)} {A : Set (Literal V)}
    {l : Literal V} (h : UPForces S A l) :
    UPForces (state f S) (literal f '' A) (literal f l) := by
  induction h with
  | hyp member => exact UPForces.hyp ⟨_, member, rfl⟩
  | @unit C l member literal_member _ ih =>
    refine UPForces.unit (Γ := state f S) (A := literal f '' A)
      (D := clause f C) ?_ ((mem_clause _ _ _).mpr ⟨l, literal_member, rfl⟩) ?_
    · exact ⟨C, member, rfl⟩
    intro k hk different
    obtain ⟨original, original_member, equal⟩ := (mem_clause _ _ _).mp hk
    have ne : original ≠ l := by
      intro same
      exact different (same ▸ equal.symm)
    simpa [← equal] using ih original original_member ne

theorem assumptions_map (f : V → W) (C : Clause V) :
    literal f '' (negLit '' (C : Set (Literal V))) =
      negLit '' (clause f C : Set (Literal W)) := by
  ext l
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨literal f k, (mem_clause _ _ _).mpr ⟨k, hk, rfl⟩, rfl⟩
  · rintro ⟨_, hk, rfl⟩
    obtain ⟨k, original_member, rfl⟩ := (mem_clause _ _ _).mp hk
    exact ⟨negLit k, ⟨k, original_member, rfl⟩, rfl⟩

theorem rup_map (f : V → W) {S : Set (Clause V)} {C : Clause V}
    (h : IsRUP S C) : IsRUP (state f S) (clause f C) := by
  obtain ⟨D, member, falsified⟩ := h
  refine ⟨clause f D, ⟨D, member, rfl⟩, ?_⟩
  intro l hl
  obtain ⟨k, hk, rfl⟩ := (mem_clause _ _ _).mp hl
  simpa [assumptions_map] using up_map f (falsified k hk)

theorem state_insert (f : V → W) (S : Set (Clause V)) (C : Clause V) :
    state f (insert C S) = insert (clause f C) (state f S) := by
  exact Set.image_insert_eq

theorem path_map (f : V → W) {S T : Set (Clause V)} {cs : List (Clause V)}
    (h : Path S cs T) : Path (state f S) (cs.map (clause f)) (state f T) := by
  induction h with
  | start => exact Path.start
  | step _ legal ih => simpa [state_insert] using Path.step ih (rup_map f legal)

theorem within_map (f : V → W) {S : Set (Clause V)} {k : ℕ}
    (h : Restriction.Within S k) : Restriction.Within (state f S) k := by
  classical
  obtain ⟨cs, T, path, terminal, bound⟩ := h
  refine ⟨cs.map (clause f), state f T, path_map f path, ?_, by simpa using bound⟩
  exact ⟨∅, terminal, by simp [clause]⟩

theorem restriction_lower_bound (f : V → W) {fixed : Set (Literal V)}
    (consistent : Restriction.Consistent fixed) {S : Set (Clause V)} {k : ℕ}
    (lower : ¬ Restriction.Within (state f (Restriction.project fixed S)) k) :
    ¬ Restriction.Within S k := by
  classical
  exact fun h => lower (within_map f (Restriction.within_project consistent h))

end VariableMap

namespace DynamicProgramming

-- Expose the chronologically first edge, despite reverse-chronological labels.
theorem path_first {S T : Set (Clause V)} {cs : List (Clause V)}
    (path : Path S cs T) :
    (cs = [] ∧ S = T) ∨ ∃ C rest, cs = rest ++ [C] ∧ IsRUP S C ∧
      Path (insert C S) rest T := by
  induction path with
  | start => exact Or.inl ⟨rfl, rfl⟩
  | @step cs T C previous legal ih =>
    right
    rcases ih with ⟨rfl, rfl⟩ | ⟨D, rest, rfl, first, suffix⟩
    · exact ⟨C, [], rfl, legal, Path.start⟩
    · exact ⟨D, C :: rest, rfl, first, Path.step suffix legal⟩

theorem within_zero (S : Set (Clause V)) :
    Restriction.Within S 0 ↔ (∅ : Clause V) ∈ S := by
  constructor
  · rintro ⟨cs, T, path, terminal, bound⟩
    rcases path_first path with ⟨rfl, rfl⟩ | ⟨C, rest, rfl, _, _⟩
    · exact terminal
    · simp at bound
  · intro terminal
    exact ⟨[], S, Path.start, terminal, le_rfl⟩

-- Exact bounded reachability recurrence. The existential ranges over ALL
-- clauses; restricting it to an experimental candidate pool changes the problem.
theorem within_succ (S : Set (Clause V)) (k : ℕ) :
    Restriction.Within S (k + 1) ↔ (∅ : Clause V) ∈ S ∨
      ∃ C, IsRUP S C ∧ Restriction.Within (insert C S) k := by
  classical
  constructor
  · rintro ⟨cs, T, path, terminal, bound⟩
    rcases path_first path with ⟨rfl, rfl⟩ | ⟨C, rest, rfl, legal, suffix⟩
    · exact Or.inl terminal
    · exact Or.inr ⟨C, legal, rest, T, suffix, terminal, by simpa using bound⟩
  · rintro (terminal | ⟨C, legal, rest, T, suffix, terminal, bound⟩)
    · exact ⟨[], S, Path.start, terminal, by simp⟩
    · exact ⟨rest ++ [C], T,
        Restriction.path_append (Path.step Path.start legal) suffix,
        terminal, by simpa using bound⟩

end DynamicProgramming

namespace Compatibility

open Restriction
variable {Q : Type} [Fintype Q]

noncomputable def seed (D : Q → Clause V) : Clause V := by
  classical
  exact Finset.univ.biUnion D

@[simp] theorem mem_seed (D : Q → Clause V) (l : Literal V) :
    l ∈ seed D ↔ ∃ q, l ∈ D q := by
  classical
  simp [seed]

-- All requested projections here are non-satisfied residual clauses. Both
-- signs are retained. Agreement on shared free literals is necessary, but
-- avoiding literals TRUE under another restriction is necessary as well.
theorem common_origin_iff (fixed : Q → Set (Literal V)) (D : Q → Clause V) :
    (∃ C : Clause V, ∀ q, ¬ Hit (fixed q) C ∧ reduce (fixed q) C = D q) ↔
    (∀ q l, l ∈ D q → Live (fixed q) l) ∧
    (∀ q r l, l ∈ D q → l ∉ fixed r ∧ (Live (fixed r) l → l ∈ D r)) := by
  classical
  constructor
  · rintro ⟨C, origin⟩
    have included : ∀ q l, l ∈ D q → l ∈ C ∧ Live (fixed q) l := by
      intro q l member
      rw [← (origin q).2] at member
      exact mem_reduce.mp member
    constructor
    · intro q l member
      exact (included q l member).2
    · intro q r l member
      have inC := (included q l member).1
      refine ⟨fun true_l => (origin r).1 ⟨l, inC, true_l⟩, ?_⟩
      intro live
      rw [← (origin r).2]
      exact mem_reduce.mpr ⟨inC, live⟩
  · rintro ⟨locally_live, compatible⟩
    refine ⟨seed D, fun q => ⟨?_, ?_⟩⟩
    · rintro ⟨l, member, true_l⟩
      obtain ⟨r, hr⟩ := (mem_seed D l).mp member
      exact (compatible r q l hr).1 true_l
    · ext l
      constructor
      · intro member
        obtain ⟨in_seed, live⟩ := mem_reduce.mp member
        obtain ⟨r, hr⟩ := (mem_seed D l).mp in_seed
        exact (compatible r q l hr).2 live
      · intro member
        exact mem_reduce.mpr
          ⟨(mem_seed D l).mpr ⟨q, member⟩, locally_live q l member⟩

end Compatibility

namespace Restriction

-- A family covering every signed literal has an idle coordinate on every
-- legal transition: either the new clause is satisfied there, or that
-- projected state already contains the empty clause. This includes empty
-- learning steps and prevents the naive N-coordinate worst-case decrement.
theorem some_idle {Q : Type} [Nonempty Q]
    (fixed : Q → Set (Literal V)) (consistent : ∀ q, Consistent (fixed q))
    (covers : ∀ l : Literal V, ∃ q, l ∈ fixed q)
    {S : Set (Clause V)} {C : Clause V} (legal : IsRUP S C) :
    ∃ q, Hit (fixed q) C ∨ (∅ : Clause V) ∈ project (fixed q) S := by
  classical
  by_cases nonempty : C.Nonempty
  · obtain ⟨l, member⟩ := nonempty
    obtain ⟨q, truth⟩ := covers l
    exact ⟨q, Or.inl ⟨l, member, truth⟩⟩
  · have emptyC : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
    subst C
    by_cases terminal : (∅ : Clause V) ∈ S
    · exact ⟨Classical.arbitrary Q, Or.inr (empty_projects terminal)⟩
    · by_contra no_idle
      apply empty_not_rup_without_units (Γ := S) ?_ legal
      intro D member
      apply Finset.one_lt_card.mp
      by_contra not_wide
      have positive : 0 < D.card := Finset.card_pos.mpr
        (Finset.nonempty_iff_ne_empty.mpr (fun equal => terminal (equal ▸ member)))
      have singleton : D.card = 1 := by omega
      obtain ⟨l, rfl⟩ := Finset.card_eq_one.mp singleton
      obtain ⟨q, false_l⟩ := covers (negLit l)
      have not_true : l ∉ fixed q := by
        simpa [neg_neg] using consistent q (negLit l) false_l
      have miss : ¬ Hit (fixed q) {l} := by simpa [Hit] using not_true
      have reduced : reduce (fixed q) {l} = ∅ := by
        ext k
        simp only [mem_reduce, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, live⟩
        exact live.2 false_l
      exact no_idle ⟨q, Or.inr ⟨{l}, member, miss, reduced⟩⟩

theorem idle_cost_budget {Q : Type} [Fintype Q] (cost : Q → ℕ)
    (bounded : ∀ q, cost q ≤ 1) (idle : ∃ q, cost q = 0) :
    (∑ q, cost q) ≤ Fintype.card Q - 1 := by
  classical
  obtain ⟨q, zero⟩ := idle
  have strict : (∑ r, cost r) < ∑ _r : Q, 1 := by
    apply Finset.sum_lt_sum (fun r _ => bounded r)
    exact ⟨q, Finset.mem_univ q, by omega⟩
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at strict
  omega

end Restriction

namespace Potential

theorem nat_path_bound (h : Set (Clause V) → ℕ) (budget : ℕ)
    (edge : ∀ S C, IsRUP S C → h S ≤ h (insert C S) + budget)
    {S T : Set (Clause V)} {cs : List (Clause V)} (path : Path S cs T) :
    h S ≤ budget * cs.length + h T := by
  induction path with
  | start => simp
  | @step cs T C _ legal ih =>
    have next := edge T C legal
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

-- An actual improvement over dividing the sum by the number of patterns.
-- Each h q is any nonnegative, consistent integer potential on its projected
-- database. Exact distances (when finite) and consistent truncated distances
-- qualify. No summation of unpartitioned full proof costs is assumed.
theorem covering_restriction_bound {Q : Type} [Fintype Q] [Nonempty Q]
    (fixed : Q → Set (Literal V)) (consistent : ∀ q, Restriction.Consistent (fixed q))
    (covers : ∀ l : Literal V, ∃ q, l ∈ fixed q)
    (h : Q → Set (Clause V) → ℕ)
    (terminal : ∀ q S, (∅ : Clause V) ∈ S → h q S = 0)
    (edge : ∀ q S C, IsRUP S C → h q S ≤ h q (insert C S) + 1)
    {S : Set (Clause V)} {k : ℕ} (within : Restriction.Within S k) :
    (∑ q, h q (Restriction.project (fixed q) S)) ≤ (Fintype.card Q - 1) * k := by
  classical
  let total := fun S => ∑ q, h q (Restriction.project (fixed q) S)
  have local_bound : ∀ S C, IsRUP S C → total S ≤
      total (insert C S) + (Fintype.card Q - 1) := by
    intro S C legal
    let cost := fun q => if Restriction.Hit (fixed q) C ∨
      (∅ : Clause V) ∈ Restriction.project (fixed q) S then 0 else 1
    have per_q : ∀ q, h q (Restriction.project (fixed q) S) ≤
        h q (Restriction.project (fixed q) (insert C S)) + cost q := by
      intro q
      by_cases hit : Restriction.Hit (fixed q) C
      · simp [Restriction.project_insert_hit hit, cost, hit]
      · by_cases finished : (∅ : Clause V) ∈ Restriction.project (fixed q) S
        · simp [terminal q _ finished]
        · simpa [Restriction.project_insert_miss hit, cost, hit, finished] using
            edge q _ _ (Restriction.rup_project (consistent q) legal hit)
    have idle : ∃ q, cost q = 0 := by
      obtain ⟨q, idle⟩ := Restriction.some_idle fixed consistent covers legal
      exact ⟨q, by simp [cost, idle]⟩
    have charge_bound := Restriction.idle_cost_budget cost
      (by intro q; simp only [cost]; split <;> omega) idle
    have sum_bound := Finset.sum_le_sum (fun q (_ : q ∈ Finset.univ) => per_q q)
    simp only [Finset.sum_add_distrib] at sum_bound
    dsimp [total]
    omega
  obtain ⟨cs, T, path, finished, length⟩ := within
  have bound := nat_path_bound total (Fintype.card Q - 1) local_bound path
  have zero : total T = 0 := Finset.sum_eq_zero
    (fun q _ => terminal q _ (Restriction.empty_projects finished))
  have length_bound := Nat.mul_le_mul_left (Fintype.card Q - 1) length
  dsimp [total] at bound zero ⊢
  omega

-- A locally verified potential certifies every path, including histories with
-- duplicate clauses. This is the certificate required of any proposed PDB.
theorem path_bound (h : Set (Clause V) → ℝ)
    (step_bound : ∀ S C, IsRUP S C → h S ≤ 1 + h (insert C S))
    {S T : Set (Clause V)} {cs : List (Clause V)} (path : Path S cs T) :
    h S ≤ cs.length + h T := by
  induction path with
  | start => simp
  | @step cs T C _ legal ih =>
    have edge := step_bound T C legal
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem admissible (h : Set (Clause V) → ℝ)
    (terminal : ∀ S, (∅ : Clause V) ∈ S → h S ≤ 0)
    (step_bound : ∀ S C, IsRUP S C → h S ≤ 1 + h (insert C S))
    {S : Set (Clause V)} {k : ℕ} (within : Restriction.Within S k) : h S ≤ k := by
  obtain ⟨cs, T, path, finished, length⟩ := within
  have bound := path_bound h step_bound path
  have final_bound := terminal T finished
  have length_bound : (cs.length : ℝ) ≤ k := by exact_mod_cast length
  linarith

-- Sound general cost partitioning. To instantiate with pattern distances,
-- those distances must be recomputed under these charges and the local edge
-- inequalities must hold for EVERY concrete legal edge, not just sampled ones.
theorem partition_admissible {Q : Type} [Fintype Q]
    (h : Q → Set (Clause V) → ℝ) (charge : Set (Clause V) → Clause V → Q → ℝ)
    (terminal : ∀ q S, (∅ : Clause V) ∈ S → h q S ≤ 0)
    (edge_bound : ∀ S C, IsRUP S C → ∀ q, h q S ≤ charge S C q + h q (insert C S))
    (budget : ∀ S C, IsRUP S C → ∑ q, charge S C q ≤ 1)
    {S : Set (Clause V)} {k : ℕ} (within : Restriction.Within S k) :
    (∑ q, h q S) ≤ k := by
  apply admissible (fun S => ∑ q, h q S) ?_ ?_ within
  · intro T finished
    exact Finset.sum_nonpos (fun q _ => terminal q T finished)
  · intro T C legal
    calc
      (∑ q, h q T) ≤ ∑ q, (charge T C q + h q (insert C T)) :=
        Finset.sum_le_sum (fun q _ => edge_bound T C legal q)
      _ = (∑ q, charge T C q) + ∑ q, h q (insert C T) := Finset.sum_add_distrib
      _ ≤ 1 + ∑ q, h q (insert C T) := by linarith [budget T C legal]

end Potential

namespace Guard

-- Every old clause has a replacement contained in that clause plus a fixed
-- guard. Under falsification of the guard, the old propagation is available.
def Subsumes [DecidableEq V] (K : Clause V) (strong weak : Set (Clause V)) : Prop :=
  ∀ D ∈ weak, ∃ E ∈ strong, E ⊆ D ∪ K

theorem up_transport [DecidableEq V] {K : Clause V} {Γ Δ : Set (Clause V)}
    {A B : Set (Literal V)} (replacement : Subsumes K Δ Γ)
    (assumptions : A ⊆ B) (guard_false : negLit '' (K : Set (Literal V)) ⊆ B)
    (safe : ¬ Conflict Δ B) {l : Literal V} (forced : UPForces Γ A l) :
    UPForces Δ B l := by
  induction forced with
  | hyp member => exact UPForces.hyp (assumptions member)
  | @unit D l member literal _ ih =>
    obtain ⟨E, inE, subset⟩ := replacement D member
    have other : ∀ k ∈ E, k ≠ l → UPForces Δ B (negLit k) := by
      intro k hk ne
      rcases Finset.mem_union.mp (subset hk) with old | guarded
      · exact ih k old ne
      · exact UPForces.hyp (guard_false ⟨k, guarded, rfl⟩)
    by_cases present : l ∈ E
    · exact UPForces.unit inE present other
    · exact False.elim (safe ⟨E, inE, fun k hk => other k hk
        (fun equal => present (equal ▸ hk))⟩)

theorem rup_transport [DecidableEq V] {K C : Clause V} {Γ Δ : Set (Clause V)}
    (replacement : Subsumes K Δ Γ) (legal : IsRUP Γ C) : IsRUP Δ (C ∪ K) := by
  classical
  let B := negLit '' ((C ∪ K : Clause V) : Set (Literal V))
  have old_assumptions : negLit '' (C : Set (Literal V)) ⊆ B := by
    rintro _ ⟨l, member, rfl⟩
    exact ⟨l, Finset.mem_union_left K member, rfl⟩
  have guard_false : negLit '' (K : Set (Literal V)) ⊆ B := by
    rintro _ ⟨l, member, rfl⟩
    exact ⟨l, Finset.mem_union_right C member, rfl⟩
  by_cases conflict : Conflict Δ B
  · exact conflict
  · obtain ⟨D, member, falsified⟩ := legal
    obtain ⟨E, inE, subset⟩ := replacement D member
    refine ⟨E, inE, fun l hl => ?_⟩
    rcases Finset.mem_union.mp (subset hl) with old | guarded
    · exact up_transport replacement old_assumptions guard_false conflict (falsified l old)
    · exact UPForces.hyp (guard_false ⟨l, guarded, rfl⟩)

theorem run_transport [DecidableEq V] (K : Clause V) {F : Set (Clause V)}
    {cs : List (Clause V)} (run : IsRUPRun F cs) :
    IsRUPRun F (cs.map (fun C => C ∪ K)) := by
  induction run with
  | nil => exact IsRUPRun.nil
  | @learn cs C previous legal ih =>
    apply IsRUPRun.learn ih
    apply rup_transport (legal := legal)
    intro D member
    rcases member with original | learned
    · exact ⟨D, Or.inl original, Finset.subset_union_left⟩
    · exact ⟨D ∪ K, Or.inr (List.mem_map.mpr ⟨D, learned, rfl⟩), fun _ h => h⟩

end Guard

namespace Restriction

-- Converse transport: fixed literals may already be derived, not just assumed.
-- This exposes exactly what the coarse placement abstractions can forget.
theorem up_unproject {fixed : Set (Literal V)} {S : Set (Clause V)}
    {A B : Set (Literal V)}
    (fixed_forced : ∀ l ∈ fixed, UPForces S A l)
    (assumed : ∀ l ∈ B, UPForces S A l)
    {l : Literal V} (forced : UPForces (project fixed S) B l) : UPForces S A l := by
  classical
  induction forced with
  | hyp member => exact assumed _ member
  | @unit D l member literal _ ih =>
    obtain ⟨E, inS, miss, rfl⟩ := member
    have inE := (mem_reduce.mp literal).1
    apply UPForces.unit inS inE
    intro k hk ne
    by_cases live : Live fixed k
    · exact ih k (mem_reduce.mpr ⟨hk, live⟩) ne
    · have not_true : k ∉ fixed := fun truth => miss ⟨k, hk, truth⟩
      have false_k : negLit k ∈ fixed := by
        by_contra false_k
        exact live ⟨not_true, false_k⟩
      exact fixed_forced _ false_k

theorem conflict_unproject {fixed : Set (Literal V)} {S : Set (Clause V)}
    {A B : Set (Literal V)}
    (fixed_forced : ∀ l ∈ fixed, UPForces S A l)
    (assumed : ∀ l ∈ B, UPForces S A l)
    (conflict : Conflict (project fixed S) B) : Conflict S A := by
  classical
  obtain ⟨D, member, falsified⟩ := conflict
  obtain ⟨E, inS, miss, rfl⟩ := member
  refine ⟨E, inS, fun l hl => ?_⟩
  by_cases live : Live fixed l
  · exact up_unproject fixed_forced assumed (falsified l (mem_reduce.mpr ⟨hl, live⟩))
  · have not_true : l ∉ fixed := fun truth => miss ⟨l, hl, truth⟩
    have false_l : negLit l ∈ fixed := by
      by_contra false_l
      exact live ⟨not_true, false_l⟩
    exact fixed_forced _ false_l

theorem rup_unproject {fixed : Set (Literal V)} {S : Set (Clause V)} {C : Clause V}
    (fixed_forced : ∀ l ∈ fixed, UPForces S (negLit '' (C : Set (Literal V))) l)
    (legal : IsRUP (project fixed S) (reduce fixed C)) : IsRUP S C := by
  classical
  apply conflict_unproject fixed_forced (conflict := legal)
  rintro _ ⟨l, member, rfl⟩
  exact UPForces.hyp ⟨l, (mem_reduce.mp member).1, rfl⟩

theorem candidate_restriction_iff {fixed : Set (Literal V)}
    (consistent : Consistent fixed) {S : Set (Clause V)} {C : Clause V}
    (miss : ¬ Hit fixed C)
    (fixed_forced : ∀ l ∈ fixed, UPForces S (negLit '' (C : Set (Literal V))) l) :
    IsRUP S C ↔ IsRUP (project fixed S) (reduce fixed C) := by
  classical
  exact ⟨fun legal => rup_project consistent legal miss, rup_unproject fixed_forced⟩

end Restriction

namespace Potential

-- Reachable states with distance profile (1,...,1,0,1,...,1) and concrete
-- distance one force these inequalities for ANY globally admissible fixed
-- linear weighting, even if consistency was not assumed.
theorem fixed_weight_obstruction {Q : Type} [Fintype Q]
    (w : Q → ℝ) (constraints : ∀ q, (∑ r, w r) - w q ≤ 1) :
    ((Fintype.card Q : ℝ) - 1) * (∑ q, w q) ≤ Fintype.card Q := by
  have summed := Finset.sum_le_sum (fun q (_ : q ∈ Finset.univ) => constraints q)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at summed
  nlinarith

end Potential

end RUPResearch

#print axioms RUPResearch.bounded_refutation_iff_path
#print axioms RUPResearch.rup_mono
#print axioms RUPResearch.fresh_step_increases_card
#print axioms RUPResearch.continuation_mono
#print axioms RUPResearch.empty_not_rup_without_units
#print axioms RUPResearch.not_rup_of_closed
#print axioms RUPResearch.run_of_subsumes
#print axioms RUPResearch.Restriction.rup_project
#print axioms RUPResearch.Restriction.path_project
#print axioms RUPResearch.Restriction.lower_bound_lift
#print axioms RUPResearch.Restriction.path_accounting
#print axioms RUPResearch.Restriction.prefix_dynamic_accounting
#print axioms RUPResearch.Restriction.fixed_weight_bound
#print axioms RUPResearch.VariableMap.rup_map
#print axioms RUPResearch.VariableMap.restriction_lower_bound
#print axioms RUPResearch.Potential.partition_admissible
#print axioms RUPResearch.DynamicProgramming.within_succ
#print axioms RUPResearch.Compatibility.common_origin_iff
#print axioms RUPResearch.Restriction.some_idle
#print axioms RUPResearch.Restriction.idle_cost_budget
#print axioms RUPResearch.Potential.covering_restriction_bound
#print axioms RUPResearch.Guard.run_transport
#print axioms RUPResearch.Potential.fixed_weight_obstruction
#print axioms RUPResearch.Restriction.candidate_restriction_iff
#print axioms RUPResearch.Restriction.conflict_unproject
