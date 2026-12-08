import MaskGeneric
import OrbitCatalog

/-!
Generic compact verifier for coverage DAGs over the released `Sem` semantics
(independent study, Claude, 2026-12-03). No PHP content.

* The checker (`CovSpec.chk`, `CovSpec.chkSeg`) is purely numeric: node states are
  bit masks `(P, N, R)` (positive literals, negative literals, remaining variables),
  certificates are lists of natural numbers. It is untrusted data + trusted Bool code.
* `CovOK` lists what an instance must prove once: an injective/surjective variable
  index, that every symmetry code decodes to a bit permutation induced by a
  permutation preserving the formula and the catalog, that catalog masks decode into
  the catalog, that UP clause masks decode to clauses of the formula, and that the
  leaf test implies `¬ IsRUP`.
* Soundness (`chk_sound`, `seg_sound`, `cov_root`, `cov_catalog`) is proved against
  the release's `Sem`, `sem_split`, `sem_rename`, `sem_subhit`, `sem_redundant`,
  `sem_leaf`, `semantic_catalog_cover` (inherited, CoverageSemantics/OrbitCatalog).
* DAG sharing: a table of shared node states; an edge either continues inline (the
  child's records follow in the stream) or names an EARLIER table entry, whose `Sem`
  fact is already established. References to the current or later entries are
  rejected, so no cyclic justification is possible.
-/

namespace PEqualNP.Outside.L_pcx_726

open PEqualNP.ProofComplexity PEqualNP.Search

/-! ## Numeric part -/

def nth? {α : Type} : List α → ℕ → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, i + 1 => nth? l i

theorem nth?_drop {α : Type} : ∀ (l : List α) (j i : ℕ), nth? l (j + i) = nth? (l.drop j) i
  | [], j, i => by rw [List.drop_nil]; rfl
  | a :: l, 0, i => by rw [Nat.zero_add, List.drop_zero]
  | a :: l, j + 1, i => by rw [Nat.add_right_comm]; exact nth?_drop l j i

theorem nth?_mem {α : Type} : ∀ {l : List α} {i : ℕ} {a : α}, nth? l i = some a → a ∈ l
  | [], _, _, h => by cases h
  | b :: l, 0, a, h => by cases h; exact List.mem_cons_self
  | b :: l, i + 1, a, h => List.mem_cons_of_mem _ (nth?_mem (l := l) (i := i) h)

/-- Bit permutation: bit `i` of `m` is moved to position `tgt[i]` (accumulated in `acc`);
stops as soon as no bit of `m` is left. -/
def pmA : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | t :: ts, m, acc =>
    bif Nat.beq m 0 then acc
    else pmA ts (Nat.shiftRight m 1)
      (bif Nat.beq (Nat.land m 1) 0 then acc else Nat.lor acc (Nat.shiftLeft 1 t))

def unpack (n k : ℕ) : ℕ × ℕ × ℕ :=
  (Nat.land k (Nat.shiftLeft 1 n - 1), Nat.land (Nat.shiftRight k n) (Nat.shiftLeft 1 n - 1),
    Nat.shiftRight k (2 * n))

def eqS (a b : ℕ × ℕ × ℕ) : Bool := Nat.beq a.1 b.1 && Nat.beq a.2.1 b.2.1 && Nat.beq a.2.2 b.2.2

/-- Instance data of the verifier. Radices: `SR` symmetry codes, `TR` table indices,
`CR` catalog indices. The shared-state table is stored in blocks of 32 entries, so a
lookup costs at most 64 list steps. -/
abbrev CovSpec : Type :=
  ℕ × ℕ × ℕ × ℕ × (ℕ → Option (List ℕ)) × List (ℕ × ℕ) × List (ℕ × ℕ) × (ℕ × ℕ → Bool) ×
    List (List ℕ)

def CovSpec.n (sp : CovSpec) : ℕ := sp.1
def CovSpec.SR (sp : CovSpec) : ℕ := sp.2.1
def CovSpec.TR (sp : CovSpec) : ℕ := sp.2.2.1
def CovSpec.CR (sp : CovSpec) : ℕ := sp.2.2.2.1
def CovSpec.sym (sp : CovSpec) : ℕ → Option (List ℕ) := sp.2.2.2.2.1
def CovSpec.catM (sp : CovSpec) : List (ℕ × ℕ) := sp.2.2.2.2.2.1
def CovSpec.GLm (sp : CovSpec) : List (ℕ × ℕ) := sp.2.2.2.2.2.2.1
def CovSpec.leafB (sp : CovSpec) : ℕ × ℕ → Bool := sp.2.2.2.2.2.2.2.1
def CovSpec.tbl (sp : CovSpec) : List (List ℕ) := sp.2.2.2.2.2.2.2.2

def CovSpec.lookT (sp : CovSpec) (i : ℕ) : Option ℕ :=
  match nth? sp.tbl (Nat.div i 32) with
  | none => none
  | some b => nth? b (Nat.mod i 32)

def actS (tgt : List ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (pmA tgt s.1 0, pmA tgt s.2.1 0, pmA tgt s.2.2 0)

namespace CovSpec
variable (sp : CovSpec)

/-- One UP step `t = 64·clause + 32·sign + bit`: every other literal of the clause is
false under `U`, so the named literal is added. -/
def stepU (t : ℕ) (U : ℕ × ℕ) : Option (ℕ × ℕ) :=
  match nth? sp.GLm (Nat.div t 64) with
  | none => none
  | some c =>
    bif Nat.testBit t 5 then
      bif Nat.testBit c.1 (Nat.mod t 32) && bsub (freeM c.1 (Nat.shiftLeft 1 (Nat.mod t 32))) U.2 &&
          bsub c.2 U.1
      then some (Nat.lor U.1 (Nat.shiftLeft 1 (Nat.mod t 32)), U.2) else none
    else
      bif Nat.testBit c.2 (Nat.mod t 32) && bsub c.1 U.2 &&
          bsub (freeM c.2 (Nat.shiftLeft 1 (Nat.mod t 32))) U.1
      then some (U.1, Nat.lor U.2 (Nat.shiftLeft 1 (Nat.mod t 32))) else none

/-- A UP trace, base-4096 digits `step + 1`. -/
def runTr : ℕ → ℕ → ℕ × ℕ → Option (ℕ × ℕ)
  | 0, x, U => bif Nat.beq x 0 then some U else none
  | f + 1, x, U => bif Nat.beq x 0 then some U else
      match sp.stepU (Nat.mod x 4096 - 1) U with
      | none => none
      | some U' => runTr f (Nat.div x 4096) U'

/-- Redundancy: `x = bit + 32·sign + 64·trace`. -/
def redB (s : ℕ × ℕ × ℕ) (x : ℕ) : Bool :=
  bif Nat.testBit x 5 then
    bif Nat.blt (Nat.mod x 32) sp.n && Nat.testBit s.1 (Nat.mod x 32) then
      match sp.runTr 16 (Nat.div x 64) (s.2.1, freeM s.1 (Nat.shiftLeft 1 (Nat.mod x 32))) with
      | some U => Nat.testBit U.2 (Nat.mod x 32)
      | none => false
    else false
  else
    bif Nat.blt (Nat.mod x 32) sp.n && Nat.testBit s.2.1 (Nat.mod x 32) then
      match sp.runTr 16 (Nat.div x 64) (freeM s.2.1 (Nat.shiftLeft 1 (Nat.mod x 32)), s.1) with
      | some U => Nat.testBit U.1 (Nat.mod x 32)
      | none => false
    else false

/-- Catalog hit: `x = catalog index + CR·symmetry code`. -/
def subB (s : ℕ × ℕ × ℕ) (x : ℕ) : Bool :=
  match nth? sp.catM (Nat.mod x sp.CR) with
  | none => false
  | some m =>
    match sp.sym (Nat.div x sp.CR) with
    | none => false
    | some tgt => bsub (pmA tgt m.1 0) s.1 && bsub (pmA tgt m.2 0) s.2.1

def leafOK (s : ℕ × ℕ × ℕ) : Bool := Nat.beq s.2.2 0 && sp.leafB (s.1, s.2.1)

/-- Decode one edge: symmetry code, then (if flagged) a shared-table index. -/
def edgeOf (fl : Bool) (x : ℕ) : (ℕ × Option ℕ) × ℕ :=
  bif fl then ((Nat.mod x sp.SR, some (Nat.mod (Nat.div x sp.SR) sp.TR)), Nat.div (Nat.div x sp.SR) sp.TR)
  else ((Nat.mod x sp.SR, none), Nat.div x sp.SR)

def edgeC (rec : ℕ × ℕ × ℕ → List ℕ → Option (List ℕ)) (j : ℕ) (e : ℕ × Option ℕ)
    (s : ℕ × ℕ × ℕ) (rs : List ℕ) : Option (List ℕ) :=
  match sp.sym e.1 with
  | none => none
  | some tgt =>
    match e.2 with
    | none => rec (actS tgt s) rs
    | some i =>
      bif Nat.blt i j then
        match sp.lookT i with
        | some k => bif eqS (unpack sp.n k) (actS tgt s) then some rs else none
        | none => none
      else none

/-- Check the inline subtree whose root has state `s`, consuming records from the stream.
Record kinds (`r mod 4`): 0 split, 1 catalog hit, 2 redundant, 3 leaf. -/
def chk : ℕ → ℕ → ℕ × ℕ × ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _ => none
  | _ + 1, _, _, [] => none
  | f + 1, j, s, r :: rs =>
    bif Nat.beq (Nat.mod r 4) 0 then
      bif Nat.blt (Nat.mod (Nat.div r 4) 32) sp.n then
        match sp.edgeC (chk f j) j (sp.edgeOf (Nat.testBit (Nat.div r 128) 0) (Nat.div r 1024)).1
            (s.1, s.2.1, freeM s.2.2 (Nat.shiftLeft 1 (Nat.mod (Nat.div r 4) 32))) rs with
        | none => none
        | some rs1 =>
          match sp.edgeC (chk f j) j (sp.edgeOf (Nat.testBit (Nat.div r 128) 1)
              (sp.edgeOf (Nat.testBit (Nat.div r 128) 0) (Nat.div r 1024)).2).1
              (s.1, Nat.lor s.2.1 (Nat.shiftLeft 1 (Nat.mod (Nat.div r 4) 32)),
                freeM s.2.2 (Nat.shiftLeft 1 (Nat.mod (Nat.div r 4) 32))) rs1 with
          | none => none
          | some rs2 =>
            sp.edgeC (chk f j) j (sp.edgeOf (Nat.testBit (Nat.div r 128) 2)
              (sp.edgeOf (Nat.testBit (Nat.div r 128) 1)
                (sp.edgeOf (Nat.testBit (Nat.div r 128) 0) (Nat.div r 1024)).2).2).1
              (Nat.lor s.1 (Nat.shiftLeft 1 (Nat.mod (Nat.div r 4) 32)), s.2.1,
                freeM s.2.2 (Nat.shiftLeft 1 (Nat.mod (Nat.div r 4) 32))) rs2
      else none
    else bif Nat.beq (Nat.mod r 4) 1 then (bif sp.subB s (Nat.div r 4) then some rs else none)
    else bif Nat.beq (Nat.mod r 4) 2 then (bif sp.redB s (Nat.div r 4) then some rs else none)
    else bif sp.leafOK s then some rs else none

/-- Check `c` consecutive table entries starting at index `j`; the whole stream must
be consumed. -/
def chkSeg (F : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, rs => rs.isEmpty
  | c + 1, j, rs =>
    match sp.lookT j with
    | none => false
    | some k =>
      match sp.chk F j (unpack sp.n k) rs with
      | none => false
      | some rs' => chkSeg F c (j + 1) rs'

end CovSpec

/-! ## Semantics and soundness -/

section CovSound
variable {W : Type} [DecidableEq W]

def remL (iv : W → ℕ) (L0 : List W) (R : ℕ) : List W := L0.filter (fun v => R.testBit (iv v))

def decC (iv : W → ℕ) (L0 : List W) (M : ℕ × ℕ) : Clause W :=
  ((L0.map (fun v => (v, true)) ++ L0.map (fun v => (v, false))).filter
    (fun l => (bif l.2 then M.1 else M.2).testBit (iv l.1))).toFinset

/-- The `Sem` fact of a mask state. -/
def SemS (G Cat : Set (Clause W)) (iv : W → ℕ) (L0 : List W) (s : ℕ × ℕ × ℕ) : Prop :=
  RUPResearch.CatalogCoverage.Sem G Cat (remL iv L0 s.2.2) (decC iv L0 (s.1, s.2.1))

/-- Obligations of an instance (proved once, independent of the certificate), as a plain
conjunction: index covers `L0`, injective, below `n`, onto `[0,n)`; symmetry codes; catalog
masks; UP clause masks; leaf test. -/
def CovOK (sp : CovSpec) (G Cat : Set (Clause W)) (iv : W → ℕ) (L0 : List W) : Prop :=
  (∀ v, v ∈ L0) ∧ Function.Injective iv ∧ (∀ v, iv v < sp.n) ∧ (∀ i < sp.n, ∃ v, iv v = i) ∧
  (∀ c tgt, sp.sym c = some tgt → tgt.length = sp.n ∧ ∃ e : Equiv.Perm W,
    L_meta_9208.Renaming.formula e G = G ∧
    (∀ M ∈ Cat, L_meta_9208.Renaming.clause e M ∈ Cat ∧
      L_meta_9208.Renaming.clause e.symm M ∈ Cat) ∧
    ∀ v, tgt.getD (iv v) 0 = iv (e v)) ∧
  (∀ m ∈ sp.catM, decC iv L0 m ∈ Cat) ∧
  (∀ c ∈ sp.GLm, ∃ D ∈ G, ∀ l, l ∈ D ↔ l ∈ denP iv c) ∧
  (∀ A, sp.leafB A = true → ¬ IsRUP G (decC iv L0 A))

section CovOKParts
variable {sp : CovSpec} {G Cat : Set (Clause W)} {iv : W → ℕ} {L0 : List W}
theorem CovOK.hL0 (ok : CovOK sp G Cat iv L0) : ∀ v, v ∈ L0 := ok.1
theorem CovOK.hinj (ok : CovOK sp G Cat iv L0) : Function.Injective iv := ok.2.1
theorem CovOK.hlt (ok : CovOK sp G Cat iv L0) : ∀ v, iv v < sp.n := ok.2.2.1
theorem CovOK.hsurj (ok : CovOK sp G Cat iv L0) : ∀ i < sp.n, ∃ v, iv v = i := ok.2.2.2.1
theorem CovOK.hsym (ok : CovOK sp G Cat iv L0) :
    ∀ c tgt, sp.sym c = some tgt → tgt.length = sp.n ∧ ∃ e : Equiv.Perm W,
      L_meta_9208.Renaming.formula e G = G ∧
      (∀ M ∈ Cat, L_meta_9208.Renaming.clause e M ∈ Cat ∧
        L_meta_9208.Renaming.clause e.symm M ∈ Cat) ∧
      ∀ v, tgt.getD (iv v) 0 = iv (e v) := ok.2.2.2.2.1
theorem CovOK.hcat (ok : CovOK sp G Cat iv L0) : ∀ m ∈ sp.catM, decC iv L0 m ∈ Cat :=
  ok.2.2.2.2.2.1
theorem CovOK.hGL (ok : CovOK sp G Cat iv L0) : ∀ c ∈ sp.GLm, ∃ D ∈ G, ∀ l, l ∈ D ↔ l ∈ denP iv c :=
  ok.2.2.2.2.2.2.1
theorem CovOK.hleaf (ok : CovOK sp G Cat iv L0) :
    ∀ A, sp.leafB A = true → ¬ IsRUP G (decC iv L0 A) := ok.2.2.2.2.2.2.2
end CovOKParts

theorem mem_decC (iv : W → ℕ) {L0 : List W} (hL0 : ∀ v, v ∈ L0) (M : ℕ × ℕ) (l : Literal W) :
    l ∈ decC iv L0 M ↔ (bif l.2 then M.1 else M.2).testBit (iv l.1) = true := by
  rcases l with ⟨v, b⟩
  simp only [decC, List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_map]
  cases b <;> simp [hL0]

theorem mem_remL (iv : W → ℕ) {L0 : List W} (hL0 : ∀ v, v ∈ L0) (R : ℕ) (v : W) :
    v ∈ remL iv L0 R ↔ R.testBit (iv v) = true := by
  simp [remL, hL0]

theorem bitAt_iff (b i : ℕ) : (Nat.shiftLeft 1 b).testBit i = true ↔ b = i := by
  rw [shl_eq, Nat.one_shiftLeft, Nat.testBit_two_pow]; simp

theorem cond_bit (c : Bool) (acc t q : ℕ) :
    (bif c then Nat.lor acc (Nat.shiftLeft 1 t) else acc).testBit q = true ↔
      acc.testBit q = true ∨ (c = true ∧ t = q) := by
  cases c
  · simp
  · simp only [Bool.cond_true, lor_eq, Nat.testBit_or, Bool.or_eq_true, bitAt_iff, true_and]

theorem bit0_beq (m : ℕ) : Nat.beq (Nat.land m 1) 0 = !m.testBit 0 := by
  rw [land_eq, Nat.and_one_is_mod, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> rw [h] <;> rfl

theorem pmA_testBit : ∀ (tgt : List ℕ) (m acc q : ℕ),
    (pmA tgt m acc).testBit q = true ↔
      acc.testBit q = true ∨ ∃ i < tgt.length, m.testBit i = true ∧ tgt.getD i 0 = q
  | [], m, acc, q => by simp [pmA]
  | t :: ts, m, acc, q => by
    rw [pmA]
    cases hm : Nat.beq m 0
    swap
    · have := Nat.eq_of_beq_eq_true hm
      subst this
      simp
    rw [Bool.cond_false, pmA_testBit ts, bit0_beq, Bool.cond_not, cond_bit]
    simp only [shr_eq, Nat.testBit_shiftRight]
    constructor
    · rintro ((h | ⟨h0, rfl⟩) | ⟨i, hi, hb, he⟩)
      · exact Or.inl h
      · exact Or.inr ⟨0, by simp, h0, rfl⟩
      · refine Or.inr ⟨i + 1, by simp; omega, by rwa [Nat.add_comm], by simpa using he⟩
    · rintro (h | ⟨i, hi, hb, he⟩)
      · exact Or.inl (Or.inl h)
      · cases i with
        | zero => exact Or.inl (Or.inr ⟨hb, by simpa using he⟩)
        | succ i =>
          refine Or.inr ⟨i, by simp at hi; omega, by rwa [Nat.add_comm], by simpa using he⟩

theorem pm_iv (iv : W → ℕ) (n : ℕ) (hinj : Function.Injective iv) (hlt : ∀ v, iv v < n)
    (hsurj : ∀ i < n, ∃ v, iv v = i) (e : Equiv.Perm W) (tgt : List ℕ) (hlen : tgt.length = n)
    (htgt : ∀ v, tgt.getD (iv v) 0 = iv (e v)) (m : ℕ) (w : W) :
    (pmA tgt m 0).testBit (iv w) = true ↔ m.testBit (iv (e.symm w)) = true := by
  rw [pmA_testBit]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨i, hi, hb, he⟩
    obtain ⟨v, rfl⟩ := hsurj i (hlen ▸ hi)
    rw [htgt] at he
    have : e v = w := hinj he
    rw [← this, Equiv.symm_apply_apply]
    exact hb
  · intro h
    exact ⟨iv (e.symm w), hlen ▸ hlt _, h, by rw [htgt, Equiv.apply_symm_apply]⟩

theorem mem_clause_iff (e : Equiv.Perm W) (A : Clause W) (l : Literal W) :
    l ∈ L_meta_9208.Renaming.clause e A ↔ (e.symm l.1, l.2) ∈ A := by
  have h := L_meta_9208.Renaming.mem_clause e A (e.symm l.1, l.2)
  have hl : L_meta_9208.Renaming.literal e (e.symm l.1, l.2) = l := by
    simp [L_meta_9208.Renaming.literal]
  rw [hl] at h
  exact h

/-- `Sem` is antitone in the remaining variables. -/
theorem sem_sub {G Cat : Set (Clause W)} {R T : List W} {A : Clause W} (h : ∀ x ∈ R, x ∈ T)
    (hs : RUPResearch.CatalogCoverage.Sem G Cat T A) : RUPResearch.CatalogCoverage.Sem G Cat R A := by
  intro C region normalized minimal
  exact hs C ⟨region.1, fun l hl => (region.2 l hl).imp id (h _)⟩ normalized minimal

/-- Literals assumed by a mask pair with polarities swapped are the negations. -/
theorem denP_swap (iv : W → ℕ) {L0 : List W} (hL0 : ∀ v, v ∈ L0) (M : ℕ × ℕ) :
    denP iv (M.2, M.1) = negLit '' (↑(decC iv L0 M) : Set (Literal W)) := by
  ext ⟨w, b⟩
  constructor
  · intro h
    refine ⟨(w, !b), ?_, by simp [negLit]⟩
    rw [Finset.mem_coe, mem_decC iv hL0]
    cases b <;> exact h
  · rintro ⟨⟨u, c⟩, hm, he⟩
    rw [Finset.mem_coe, mem_decC iv hL0] at hm
    simp only [negLit, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    cases c <;> exact hm

/-- Level-0 robustness of the negated clause refutes RUP (generic, for leaf tests). -/
theorem not_rup_of_rob0 {G : Set (Clause W)} {C : Clause W}
    (h : RobS G 0 (negLit '' (↑C : Set (Literal W)))) : ¬ IsRUP G C := by
  obtain ⟨U, hS, hC, hK, -⟩ := h
  have shield : ∀ l, UPForces G (negLit '' (↑C : Set (Literal W))) l → l ∈ U := by
    intro l hl
    induction hl with
    | hyp h => exact hS h
    | unit hD hl _ ih => exact hC _ hD _ hl (fun l' hl' hne => ih l' hl' hne)
  rintro ⟨D, hD, hall⟩
  obtain ⟨l, hl, hn⟩ := hK D hD
  exact hn (shield _ (hall l hl))

variable {sp : CovSpec} {G Cat : Set (Clause W)} {iv : W → ℕ} {L0 : List W}

theorem decC_act (ok : CovOK sp G Cat iv L0) {e : Equiv.Perm W} {tgt : List ℕ}
    (hlen : tgt.length = sp.n) (htgt : ∀ v, tgt.getD (iv v) 0 = iv (e v)) (M : ℕ × ℕ) :
    decC iv L0 (pmA tgt M.1 0, pmA tgt M.2 0) = L_meta_9208.Renaming.clause e (decC iv L0 M) := by
  ext ⟨w, b⟩
  rw [mem_clause_iff, mem_decC iv ok.hL0, mem_decC iv ok.hL0]
  cases b
  · exact pm_iv iv sp.n ok.hinj ok.hlt ok.hsurj e tgt hlen htgt M.2 w
  · exact pm_iv iv sp.n ok.hinj ok.hlt ok.hsurj e tgt hlen htgt M.1 w

theorem remL_act (ok : CovOK sp G Cat iv L0) {e : Equiv.Perm W} {tgt : List ℕ}
    (hlen : tgt.length = sp.n) (htgt : ∀ v, tgt.getD (iv v) 0 = iv (e v)) (R : ℕ) :
    ((remL iv L0 R).map e).toFinset = (remL iv L0 (pmA tgt R 0)).toFinset := by
  ext w
  simp only [List.mem_toFinset, List.mem_map, mem_remL iv ok.hL0,
    pm_iv iv sp.n ok.hinj ok.hlt ok.hsurj e tgt hlen htgt]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [Equiv.symm_apply_apply]
    exact hv
  · intro h
    exact ⟨e.symm w, h, Equiv.apply_symm_apply e w⟩

theorem sem_edge (ok : CovOK sp G Cat iv L0) {c : ℕ} {tgt : List ℕ} (h : sp.sym c = some tgt)
    (s : ℕ × ℕ × ℕ) (child : SemS G Cat iv L0 (actS tgt s)) : SemS G Cat iv L0 s := by
  obtain ⟨hlen, e, hG, hC, htgt⟩ := ok.hsym c tgt h
  exact RUPResearch.CatalogCoverage.sem_rename e hG (fun M hM => (hC M hM).2)
    (decC_act ok hlen htgt (s.1, s.2.1)).symm (remL_act ok hlen htgt s.2.2) child

theorem decC_insP (ok : CovOK sp G Cat iv L0) (P N : ℕ) (v : W) :
    decC iv L0 (Nat.lor P (Nat.shiftLeft 1 (iv v)), N) = insert (v, true) (decC iv L0 (P, N)) := by
  ext ⟨w, b⟩
  rw [Finset.mem_insert, mem_decC iv ok.hL0, mem_decC iv ok.hL0]
  cases b
  · simp
  · simp only [Bool.cond_true, lor_eq, Nat.testBit_or, Bool.or_eq_true, bitAt_iff, Prod.mk.injEq,
      and_true]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (ok.hinj h).symm
    · rintro (rfl | h)
      · exact Or.inr rfl
      · exact Or.inl h

theorem decC_insN (ok : CovOK sp G Cat iv L0) (P N : ℕ) (v : W) :
    decC iv L0 (P, Nat.lor N (Nat.shiftLeft 1 (iv v))) = insert (v, false) (decC iv L0 (P, N)) := by
  ext ⟨w, b⟩
  rw [Finset.mem_insert, mem_decC iv ok.hL0, mem_decC iv ok.hL0]
  cases b
  · simp only [Bool.cond_false, lor_eq, Nat.testBit_or, Bool.or_eq_true, bitAt_iff, Prod.mk.injEq,
      and_true]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (ok.hinj h).symm
    · rintro (rfl | h)
      · exact Or.inr rfl
      · exact Or.inl h
  · simp

theorem remL_split (ok : CovOK sp G Cat iv L0) (R : ℕ) (v : W) :
    ∀ x ∈ remL iv L0 R, x ∈ v :: remL iv L0 (freeM R (Nat.shiftLeft 1 (iv v))) := by
  intro x hx
  rw [mem_remL iv ok.hL0] at hx
  by_cases h : x = v
  · exact h ▸ List.mem_cons_self
  · apply List.mem_cons_of_mem
    rw [mem_remL iv ok.hL0, freeM_testBit, hx, Bool.true_and, Bool.not_eq_true']
    cases hb : (Nat.shiftLeft 1 (iv v)).testBit (iv x)
    · rfl
    · exact absurd (ok.hinj ((bitAt_iff _ _).mp hb)).symm h

theorem sem_splitM (ok : CovOK sp G Cat iv L0) (s : ℕ × ℕ × ℕ) (v : W)
    (h0 : SemS G Cat iv L0 (s.1, s.2.1, freeM s.2.2 (Nat.shiftLeft 1 (iv v))))
    (hN : SemS G Cat iv L0 (s.1, Nat.lor s.2.1 (Nat.shiftLeft 1 (iv v)),
      freeM s.2.2 (Nat.shiftLeft 1 (iv v))))
    (hP : SemS G Cat iv L0 (Nat.lor s.1 (Nat.shiftLeft 1 (iv v)), s.2.1,
      freeM s.2.2 (Nat.shiftLeft 1 (iv v)))) :
    SemS G Cat iv L0 s := by
  unfold SemS at *
  apply sem_sub (remL_split ok s.2.2 v)
  apply RUPResearch.CatalogCoverage.sem_split h0
  · rw [← decC_insN ok]; exact hN
  · rw [← decC_insP ok]; exact hP

theorem sem_subM (ok : CovOK sp G Cat iv L0) (s : ℕ × ℕ × ℕ) (x : ℕ) (h : sp.subB s x = true) :
    SemS G Cat iv L0 s := by
  unfold CovSpec.subB at h
  split at h
  · cases h
  · rename_i m hm
    split at h
    · cases h
    · rename_i tgt ht
      simp only [Bool.and_eq_true] at h
      obtain ⟨hlen, e, -, hC, htgt⟩ := ok.hsym _ tgt ht
      unfold SemS
      apply RUPResearch.CatalogCoverage.sem_subhit
        (M := decC iv L0 (pmA tgt m.1 0, pmA tgt m.2 0))
      · rw [decC_act ok hlen htgt]
        exact (hC _ (ok.hcat m (nth?_mem hm))).1
      · intro l hl
        rcases l with ⟨w, b⟩
        rw [mem_decC iv ok.hL0] at hl ⊢
        cases b
        · exact bsub_sound h.2 _ hl
        · exact bsub_sound h.1 _ hl

theorem stepU_sound (ok : CovOK sp G Cat iv L0) {X : Set (Literal W)} {t : ℕ} {U U' : ℕ × ℕ}
    (h : sp.stepU t U = some U') (hU : ∀ x ∈ denP iv U, UPForces G X x) :
    ∀ x ∈ denP iv U', UPForces G X x := by
  unfold CovSpec.stepU at h
  split at h
  · cases h
  · rename_i c hc
    obtain ⟨D, hD, hDc⟩ := ok.hGL c (nth?_mem hc)
    have negm : ∀ u (sb : Bool), (bif !sb then U.1 else U.2).testBit (iv u) = true →
        UPForces G X (negLit (u, sb)) := fun u sb hb => hU _ hb
    cases hs : Nat.testBit t 5
    · simp only [hs, Bool.cond_false] at h
      cases hcond : (Nat.testBit c.2 (Nat.mod t 32) && bsub c.1 U.2 &&
          bsub (freeM c.2 (Nat.shiftLeft 1 (Nat.mod t 32))) U.1)
      · simp only [hcond, Bool.cond_false] at h; cases h
      · simp only [hcond, Bool.cond_true, Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨⟨hl, h1⟩, h2⟩ := hcond
        rintro ⟨w, b⟩ hx
        cases b
        · simp only [denP, Set.mem_ofPred_eq, Bool.cond_false, lor_eq, Nat.testBit_or,
            Bool.or_eq_true, bitAt_iff] at hx
          rcases hx with hx | hx
          · exact hU _ hx
          · apply UPForces.unit hD ((hDc _).mpr (by simp only [denP, Set.mem_ofPred_eq, Bool.cond_false]; rw [← hx]; exact hl))
            rintro ⟨u, sb⟩ hu hne
            have hu' := (hDc _).mp hu
            cases sb
            · simp only [denP, Set.mem_ofPred_eq, Bool.cond_false] at hu'
              apply negm u false
              simp only [Bool.not_false, Bool.cond_true]
              apply bsub_sound h2
              rw [freeM_testBit, hu', Bool.true_and, Bool.not_eq_true']
              cases hb : (Nat.shiftLeft 1 (Nat.mod t 32)).testBit (iv u)
              · rfl
              · exact (hne (by rw [ok.hinj (((bitAt_iff _ _).mp hb).symm.trans hx)])).elim
            · simp only [denP, Set.mem_ofPred_eq, Bool.cond_true] at hu'
              exact negm u true (by simpa using bsub_sound h1 _ hu')
        · simp only [denP, Set.mem_ofPred_eq, Bool.cond_true] at hx
          exact hU _ hx
    · simp only [hs, Bool.cond_true] at h
      cases hcond : (Nat.testBit c.1 (Nat.mod t 32) &&
          bsub (freeM c.1 (Nat.shiftLeft 1 (Nat.mod t 32))) U.2 && bsub c.2 U.1)
      · simp only [hcond, Bool.cond_false] at h; cases h
      · simp only [hcond, Bool.cond_true, Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨⟨hl, h1⟩, h2⟩ := hcond
        rintro ⟨w, b⟩ hx
        cases b
        · simp only [denP, Set.mem_ofPred_eq, Bool.cond_false] at hx
          exact hU _ hx
        · simp only [denP, Set.mem_ofPred_eq, Bool.cond_true, lor_eq, Nat.testBit_or,
            Bool.or_eq_true, bitAt_iff] at hx
          rcases hx with hx | hx
          · exact hU _ hx
          · apply UPForces.unit hD ((hDc _).mpr (by simp only [denP, Set.mem_ofPred_eq, Bool.cond_true]; rw [← hx]; exact hl))
            rintro ⟨u, sb⟩ hu hne
            have hu' := (hDc _).mp hu
            cases sb
            · simp only [denP, Set.mem_ofPred_eq, Bool.cond_false] at hu'
              exact negm u false (by simpa using bsub_sound h2 _ hu')
            · simp only [denP, Set.mem_ofPred_eq, Bool.cond_true] at hu'
              apply negm u true
              simp only [Bool.not_true, Bool.cond_false]
              apply bsub_sound h1
              rw [freeM_testBit, hu', Bool.true_and, Bool.not_eq_true']
              cases hb : (Nat.shiftLeft 1 (Nat.mod t 32)).testBit (iv u)
              · rfl
              · exact (hne (by rw [ok.hinj (((bitAt_iff _ _).mp hb).symm.trans hx)])).elim

theorem runTr_sound (ok : CovOK sp G Cat iv L0) {X : Set (Literal W)} :
    ∀ (f x : ℕ) (U U' : ℕ × ℕ), sp.runTr f x U = some U' →
      (∀ y ∈ denP iv U, UPForces G X y) → ∀ y ∈ denP iv U', UPForces G X y
  | 0, x, U, U', h, hU => by
    simp only [CovSpec.runTr] at h
    cases hx : Nat.beq x 0
    · simp only [hx, Bool.cond_false] at h; cases h
    · simp only [hx, Bool.cond_true, Option.some.injEq] at h; subst h; exact hU
  | f + 1, x, U, U', h, hU => by
    simp only [CovSpec.runTr] at h
    cases hx : Nat.beq x 0
    · simp only [hx, Bool.cond_false] at h
      split at h
      · cases h
      · rename_i U1 hs
        exact runTr_sound ok f _ U1 U' h (stepU_sound ok hs hU)
    · simp only [hx, Bool.cond_true, Option.some.injEq] at h; subst h; exact hU

theorem sem_redM (ok : CovOK sp G Cat iv L0) (s : ℕ × ℕ × ℕ) (x : ℕ) (h : sp.redB s x = true) :
    SemS G Cat iv L0 s := by
  unfold CovSpec.redB at h
  unfold SemS
  cases hs : Nat.testBit x 5
  · simp only [hs, Bool.cond_false] at h
    cases hc : (Nat.blt (Nat.mod x 32) sp.n && Nat.testBit s.2.1 (Nat.mod x 32))
    · simp only [hc, Bool.cond_false] at h; cases h
    · simp only [hc, Bool.cond_true] at h
      simp only [Bool.and_eq_true, Nat.blt_eq] at hc
      obtain ⟨v, hv⟩ := ok.hsurj _ hc.1
      split at h
      · rename_i U hr
        have hf := runTr_sound ok (X := denP iv (freeM s.2.1 (Nat.shiftLeft 1 (Nat.mod x 32)), s.1))
          16 _ _ U hr (fun y hy => UPForces.hyp hy) (v, true) (by simp only [denP, Set.mem_ofPred_eq, Bool.cond_true]; rw [hv]; exact h)
        apply RUPResearch.CatalogCoverage.sem_redundant (l := (v, false))
        · rw [mem_decC iv ok.hL0]; simp only [Bool.cond_false]; rw [hv]; exact hc.2
        · refine L_meta_9208.up_mono (Set.Subset.refl _) ?_ hf
          rintro ⟨w, b⟩ hw
          cases b
          · refine ⟨(w, true), ?_, rfl⟩
            rw [Finset.mem_coe, Finset.mem_erase, mem_decC iv ok.hL0]
            simp only [denP, Set.mem_ofPred_eq, Bool.cond_false] at hw
            exact ⟨by simp, hw⟩
          · refine ⟨(w, false), ?_, rfl⟩
            rw [Finset.mem_coe, Finset.mem_erase, mem_decC iv ok.hL0]
            simp only [denP, Set.mem_ofPred_eq, Bool.cond_true, freeM_testBit, Bool.and_eq_true,
              Bool.not_eq_true'] at hw
            refine ⟨fun e => ?_, hw.1⟩
            have : w = v := (Prod.mk.inj e).1
            subst this
            rw [hv, (bitAt_iff _ _).mpr rfl] at hw
            cases hw.2
      · cases h
  · simp only [hs, Bool.cond_true] at h
    cases hc : (Nat.blt (Nat.mod x 32) sp.n && Nat.testBit s.1 (Nat.mod x 32))
    · simp only [hc, Bool.cond_false] at h; cases h
    · simp only [hc, Bool.cond_true] at h
      simp only [Bool.and_eq_true, Nat.blt_eq] at hc
      obtain ⟨v, hv⟩ := ok.hsurj _ hc.1
      split at h
      · rename_i U hr
        have hf := runTr_sound ok (X := denP iv (s.2.1, freeM s.1 (Nat.shiftLeft 1 (Nat.mod x 32))))
          16 _ _ U hr (fun y hy => UPForces.hyp hy) (v, false) (by simp only [denP, Set.mem_ofPred_eq, Bool.cond_false]; rw [hv]; exact h)
        apply RUPResearch.CatalogCoverage.sem_redundant (l := (v, true))
        · rw [mem_decC iv ok.hL0]; simp only [Bool.cond_true]; rw [hv]; exact hc.2
        · refine L_meta_9208.up_mono (Set.Subset.refl _) ?_ hf
          rintro ⟨w, b⟩ hw
          cases b
          · refine ⟨(w, true), ?_, rfl⟩
            rw [Finset.mem_coe, Finset.mem_erase, mem_decC iv ok.hL0]
            simp only [denP, Set.mem_ofPred_eq, Bool.cond_false, freeM_testBit, Bool.and_eq_true,
              Bool.not_eq_true'] at hw
            refine ⟨fun e => ?_, hw.1⟩
            have : w = v := (Prod.mk.inj e).1
            subst this
            rw [hv, (bitAt_iff _ _).mpr rfl] at hw
            cases hw.2
          · refine ⟨(w, false), ?_, rfl⟩
            rw [Finset.mem_coe, Finset.mem_erase, mem_decC iv ok.hL0]
            simp only [denP, Set.mem_ofPred_eq, Bool.cond_true] at hw
            exact ⟨by simp, hw⟩
      · cases h

theorem sem_leafM (ok : CovOK sp G Cat iv L0) (s : ℕ × ℕ × ℕ) (h : sp.leafOK s = true) :
    SemS G Cat iv L0 s := by
  simp only [CovSpec.leafOK, Bool.and_eq_true] at h
  have hR : s.2.2 = 0 := Nat.eq_of_beq_eq_true h.1
  unfold SemS
  rw [hR, show remL iv L0 0 = [] by simp [remL]]
  exact RUPResearch.CatalogCoverage.sem_leaf (ok.hleaf _ h.2)

theorem unpack_eq {n k : ℕ} {s : ℕ × ℕ × ℕ} (h : eqS (unpack n k) s = true) : unpack n k = s := by
  simp only [eqS, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rcases s with ⟨a, b, c⟩
  exact Prod.ext (Nat.eq_of_beq_eq_true h1) (Prod.ext (Nat.eq_of_beq_eq_true h2) (Nat.eq_of_beq_eq_true h3))

/-- The facts of the first `j` table entries. -/
def TblOK (sp : CovSpec) (G Cat : Set (Clause W)) (iv : W → ℕ) (L0 : List W) (j : ℕ) : Prop :=
  ∀ i < j, ∀ k, sp.lookT i = some k → SemS G Cat iv L0 (unpack sp.n k)

theorem edgeC_sound (ok : CovOK sp G Cat iv L0) {j : ℕ} (htbl : TblOK sp G Cat iv L0 j)
    {rec : ℕ × ℕ × ℕ → List ℕ → Option (List ℕ)}
    (hrec : ∀ t rs rs', rec t rs = some rs' → SemS G Cat iv L0 t)
    {e : ℕ × Option ℕ} {s : ℕ × ℕ × ℕ} {rs rs' : List ℕ} (h : sp.edgeC rec j e s rs = some rs') :
    SemS G Cat iv L0 s := by
  unfold CovSpec.edgeC at h
  split at h
  · cases h
  · rename_i tgt ht
    apply sem_edge ok ht
    split at h
    · exact hrec _ _ _ h
    · rename_i i _
      cases hi : Nat.blt i j
      · simp only [hi, Bool.cond_false] at h; cases h
      · simp only [hi, Bool.cond_true] at h
        split at h
        · rename_i k hk
          cases he : eqS (unpack sp.n k) (actS tgt s)
          · simp only [he, Bool.cond_false] at h; cases h
          · rw [← unpack_eq he]
            exact htbl i (Nat.blt_eq.mp hi) k hk
        · cases h

theorem chk_sound (ok : CovOK sp G Cat iv L0) {j : ℕ} (htbl : TblOK sp G Cat iv L0 j) :
    ∀ (f : ℕ) (s : ℕ × ℕ × ℕ) (rs rs' : List ℕ), sp.chk f j s rs = some rs' → SemS G Cat iv L0 s
  | 0, s, rs, rs', h => by simp [CovSpec.chk] at h
  | f + 1, s, [], rs', h => by simp [CovSpec.chk] at h
  | f + 1, s, r :: rs, rs', h => by
    have ih : ∀ t rs rs', sp.chk f j t rs = some rs' → SemS G Cat iv L0 t :=
      fun t rs rs' h => chk_sound ok htbl f t rs rs' h
    simp only [CovSpec.chk] at h
    cases k0 : Nat.beq (Nat.mod r 4) 0
    · simp only [k0, Bool.cond_false] at h
      cases k1 : Nat.beq (Nat.mod r 4) 1
      · simp only [k1, Bool.cond_false] at h
        cases k2 : Nat.beq (Nat.mod r 4) 2
        · simp only [k2, Bool.cond_false] at h
          cases hl : sp.leafOK s
          · simp only [hl, Bool.cond_false] at h; cases h
          · exact sem_leafM ok s hl
        · simp only [k2, Bool.cond_true] at h
          cases hr : sp.redB s (Nat.div r 4)
          · simp only [hr, Bool.cond_false] at h; cases h
          · exact sem_redM ok s _ hr
      · simp only [k1, Bool.cond_true] at h
        cases hb : sp.subB s (Nat.div r 4)
        · simp only [hb, Bool.cond_false] at h; cases h
        · exact sem_subM ok s _ hb
    · simp only [k0, Bool.cond_true] at h
      cases hb : Nat.blt (Nat.mod (Nat.div r 4) 32) sp.n
      · simp only [hb, Bool.cond_false] at h; cases h
      · simp only [hb, Bool.cond_true] at h
        obtain ⟨v, hv⟩ := ok.hsurj _ (Nat.blt_eq.mp hb)
        split at h
        · cases h
        · rename_i rs1 h0
          split at h
          · cases h
          · rename_i rs2 h1
            apply sem_splitM ok s v
            · rw [hv]; exact edgeC_sound ok htbl ih h0
            · rw [hv]; exact edgeC_sound ok htbl ih h1
            · rw [hv]; exact edgeC_sound ok htbl ih h

theorem seg_sound (ok : CovOK sp G Cat iv L0) (F : ℕ) :
    ∀ (c j : ℕ) (rs : List ℕ), TblOK sp G Cat iv L0 j →
      sp.chkSeg F c j rs = true → TblOK sp G Cat iv L0 (j + c)
  | 0, j, rs, ht, _ => ht
  | c + 1, j, rs, ht, h => by
    simp only [CovSpec.chkSeg] at h
    split at h
    · cases h
    · rename_i k hk
      split at h
      · cases h
      · rename_i rs' hchk
        have hs := chk_sound ok ht F _ rs rs' hchk
        have ht' : TblOK sp G Cat iv L0 (j + 1) := by
          intro i hi k' hk'
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · exact ht i hi k' hk'
          · rw [hk] at hk'
            cases hk'
            exact hs
        have := seg_sound ok F c (j + 1) rs' ht' h
        rwa [Nat.add_assoc, Nat.add_comm 1 c] at this

theorem tbl_zero : TblOK sp G Cat iv L0 0 := fun _ hi => absurd hi (Nat.not_lt_zero _)

/-- The root entry: empty clause, all variables remaining. -/
theorem cov_root (ok : CovOK sp G Cat iv L0) {j jr kr : ℕ} (ht : TblOK sp G Cat iv L0 j)
    (hj : jr < j) (hk : sp.lookT jr = some kr)
    (hr : unpack sp.n kr = (0, 0, Nat.shiftLeft 1 sp.n - 1)) (L : List W) :
    RUPResearch.CatalogCoverage.Sem G Cat L ∅ := by
  have h := ht jr hj kr hk
  rw [hr] at h
  unfold SemS at h
  have e : decC iv L0 ((0 : ℕ), (0 : ℕ)) = ∅ := by
    ext ⟨w, b⟩
    rw [mem_decC iv ok.hL0]
    cases b <;> simp
  rw [e] at h
  refine sem_sub (fun x _ => ?_) h
  rw [mem_remL iv ok.hL0, shl_eq, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  simpa using ok.hlt x

theorem cov_catalog [Fintype W] (ok : CovOK sp G Cat iv L0) {j jr kr : ℕ}
    (ht : TblOK sp G Cat iv L0 j) (hj : jr < j) (hk : sp.lookT jr = some kr)
    (hr : unpack sp.n kr = (0, 0, Nat.shiftLeft 1 sp.n - 1)) :
    ∀ C, IsRUP G C → (¬ ∃ l ∈ C, negLit l ∈ C) → ∃ M ∈ Cat, M ⊆ C :=
  RUPResearch.CatalogCoverage.semantic_catalog_cover (cov_root ok ht hj hk hr _)

end CovSound

end PEqualNP.Outside.L_pcx_726
