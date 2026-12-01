import KernelSupport

namespace RUPResearch.KernelCertificate
open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208
variable {V : Type} [DecidableEq V]

abbrev UnitStep (V : Type) := Clause V × Literal V

def ValidStep (G : List (Clause V)) (U : Finset (Literal V)) (s : UnitStep V) : Prop :=
  s.1 ∈ G ∧ s.2 ∈ s.1 ∧ ∀ l ∈ s.1, l ≠ s.2 → negLit l ∈ U

instance (G : List (Clause V)) (U : Finset (Literal V)) (s : UnitStep V) :
    Decidable (ValidStep G U s) := by unfold ValidStep; infer_instance

def trace (U : Finset (Literal V)) : List (UnitStep V) → Finset (Literal V)
  | [] => U
  | s::ss => trace (insert s.2 U) ss

def ValidTrace (G : List (Clause V)) (U : Finset (Literal V)) : List (UnitStep V) → Prop
  | [] => True
  | s::ss => ValidStep G U s ∧ ValidTrace G (insert s.2 U) ss

instance (G : List (Clause V)) (U : Finset (Literal V)) (steps : List (UnitStep V)) :
    Decidable (ValidTrace G U steps) := by
  induction steps generalizing U with
  | nil => exact isTrue trivial
  | cons s ss ih => exact instDecidableAnd

theorem trace_sound {G : List (Clause V)} {A : Set (Literal V)} :
    ∀ (steps : List (UnitStep V)) (U : Finset (Literal V)),
      ValidTrace G U steps → (∀ l ∈ U, UPForces {D | D ∈ G} A l) →
      ∀ l ∈ trace U steps, UPForces {D | D ∈ G} A l := by
  intro steps
  induction steps with
  | nil => intro U _ includes; exact includes
  | cons s ss ih =>
    intro U valid includes
    have step : UPForces {D | D ∈ G} A s.2 :=
      UPForces.unit valid.1.1 valid.1.2.1 (fun l hl ne => includes _ (valid.1.2.2 l hl ne))
    apply ih (insert s.2 U) valid.2
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | old
    · exact step
    · exact includes l old

theorem checked_trace {G : List (Clause V)} {A : Finset (Literal V)}
    {steps : List (UnitStep V)} (valid : ValidTrace G A steps)
    {l : Literal V} (member : l ∈ trace A steps) : UPForces {D | D ∈ G} (↑A) l :=
  trace_sound steps A valid (fun _ h => UPForces.hyp h) l member

theorem php_redundant_trace {m n : ℕ} (C : Clause (Fin m × Fin n)) (l : Literal (Fin m × Fin n))
    (steps : List (UnitStep (Fin m × Fin n)))
    (valid : ValidTrace (phpList m n) ((C.erase l).image negLit) steps)
    (member : negLit l ∈ trace ((C.erase l).image negLit) steps) :
    UPForces (PHP m n) (negLit '' (↑(C.erase l) : Set (Literal (Fin m × Fin n)))) (negLit l) := by
  simpa only [phpList_formula, Finset.coe_image] using checked_trace valid member

theorem php_safe {m n : ℕ} (C : Clause (Fin m × Fin n))
    (U : Finset (Literal (Fin m × Fin n))) (good : Good (phpList m n) U)
    (includes : ∀ l ∈ C, negLit l ∈ U) : ¬ IsRUP (PHP m n) C := by
  rw [← phpList_formula]
  apply not_rup (G := {D | D ∈ phpList m n}) (U := (↑U : Set (Literal (Fin m × Fin n)))) good.1 good.2.1
  rintro _ ⟨l,hl,rfl⟩
  exact includes l hl

end RUPResearch.KernelCertificate

#print axioms RUPResearch.KernelCertificate.php_redundant_trace
#print axioms RUPResearch.KernelCertificate.php_safe
