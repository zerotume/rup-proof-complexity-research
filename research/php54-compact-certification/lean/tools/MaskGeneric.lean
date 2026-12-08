import RobDefs

/-!
Generic bitmask layer (independent study, Claude, 2026-12-02). No PHP content.

* Literal sets as a pair of variable masks `(positive, negative)` under an index map.
* Trusted checks (`bsub`, `bdisj`, `clauseP`, `falsB`) with soundness proofs.
* `rob0_of_goods`: a level-0 robustness witness from per-clause facts.
* `enum` / `Covered`: enumeration of all sets of at most `k` added negative
  literals, stated so that the computation can be split across declarations.
Kernel-evaluated definitions use primitive `Nat` operations.
-/

namespace PEqualNP.Outside.L_pcx_726

open PEqualNP.ProofComplexity PEqualNP.Search

section MaskGeneric
variable {W : Type} [DecidableEq W]

theorem land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
theorem xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem shl_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl

/-- `a ⊆ b` as bit sets. -/
def bsub (a b : ℕ) : Bool := Nat.beq (Nat.land a b) a
/-- `a`, `b` share no bit. -/
def bdisj (a b : ℕ) : Bool := Nat.beq (Nat.land a b) 0
/-- `a ≠ 0`. -/
def bnz (a : ℕ) : Bool := !(Nat.beq a 0)

theorem bsub_sound {a b : ℕ} (h : bsub a b = true) (i : ℕ) (hi : a.testBit i = true) :
    b.testBit i = true := by
  have e : a &&& b = a := by simpa [bsub, land_eq] using h
  have := congrArg (fun x => x.testBit i) e
  simp only [Nat.testBit_and, hi, Bool.true_and] at this
  exact this

theorem bdisj_sound {a b : ℕ} (h : bdisj a b = true) (i : ℕ) :
    ¬ (a.testBit i = true ∧ b.testBit i = true) := by
  have e : a &&& b = 0 := by simpa [bdisj, land_eq] using h
  rintro ⟨ha, hb⟩
  have := congrArg (fun x => x.testBit i) e
  simp [Nat.testBit_and, ha, hb] at this

theorem bnz_sound {a : ℕ} (h : bnz a = true) : a ≠ 0 := by
  intro e; subst e; simp [bnz] at h

/-- Literal set of a (positive, negative) pair of variable masks. -/
def denP (iv : W → ℕ) (U : ℕ × ℕ) : Set (Literal W) :=
  {l | (bif l.2 then U.1 else U.2).testBit (iv l.1) = true}

def mP (iv : W → ℕ) : List (Literal W) → ℕ
  | [] => 0
  | l :: d => bif l.2 then mP iv d ||| (1 <<< iv l.1) else mP iv d

def mN (iv : W → ℕ) : List (Literal W) → ℕ
  | [] => 0
  | l :: d => bif l.2 then mN iv d else mN iv d ||| (1 <<< iv l.1)

theorem mP_testBit (iv : W → ℕ) (d : List (Literal W)) (i : ℕ) :
    (mP iv d).testBit i = true ↔ ∃ l ∈ d, l.2 = true ∧ iv l.1 = i := by
  induction d with
  | nil => simp [mP]
  | cons l d ih =>
    rcases l with ⟨v, b⟩
    cases b
    · simp only [mP, cond_false, ih, List.mem_cons]
      constructor
      · rintro ⟨l, hl, h⟩; exact ⟨l, Or.inr hl, h⟩
      · rintro ⟨l, rfl | hl, h⟩
        · simp at h
        · exact ⟨l, hl, h⟩
    · simp only [mP, cond_true, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
        Bool.or_eq_true, ih, decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro (⟨l, hl, h⟩ | h)
        · exact ⟨l, Or.inr hl, h⟩
        · exact ⟨(v, true), Or.inl rfl, rfl, h⟩
      · rintro ⟨l, rfl | hl, h⟩
        · exact Or.inr h.2
        · exact Or.inl ⟨l, hl, h⟩

theorem mN_testBit (iv : W → ℕ) (d : List (Literal W)) (i : ℕ) :
    (mN iv d).testBit i = true ↔ ∃ l ∈ d, l.2 = false ∧ iv l.1 = i := by
  induction d with
  | nil => simp [mN]
  | cons l d ih =>
    rcases l with ⟨v, b⟩
    cases b
    · simp only [mN, cond_false, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
        Bool.or_eq_true, ih, decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro (⟨l, hl, h⟩ | h)
        · exact ⟨l, Or.inr hl, h⟩
        · exact ⟨(v, false), Or.inl rfl, rfl, h⟩
      · rintro ⟨l, rfl | hl, h⟩
        · exact Or.inr h.2
        · exact Or.inl ⟨l, hl, h⟩
    · simp only [mN, cond_true, ih, List.mem_cons]
      constructor
      · rintro ⟨l, hl, h⟩; exact ⟨l, Or.inr hl, h⟩
      · rintro ⟨l, rfl | hl, h⟩
        · simp at h
        · exact ⟨l, hl, h⟩

/-- Literals of a clause mask that are not falsified by mask `u`. -/
def freeM (d u : ℕ) : ℕ := Nat.xor d (Nat.land d u)

theorem freeM_testBit (d u i : ℕ) : (freeM d u).testBit i = (d.testBit i && !u.testBit i) := by
  simp only [freeM, xor_eq, land_eq, Nat.testBit_xor, Nat.testBit_and]
  cases d.testBit i <;> cases u.testBit i <;> rfl

theorem two_bits {x : ℕ} (h : x &&& (x - 1) ≠ 0) :
    ∃ i j, i ≠ j ∧ x.testBit i = true ∧ x.testBit j = true := by
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero h
  rw [Nat.testBit_and, Bool.and_eq_true] at hj
  have pos : x ≠ 0 := by intro e; subst e; simp at h
  have lt : x &&& (x - 1) < x := lt_of_le_of_lt Nat.and_le_right (by omega)
  have ne : x &&& (x - 1) ≠ x := ne_of_lt lt
  by_contra hno
  apply ne
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases hx : x.testBit i
  · simp
  · by_cases e : i = j
    · subst e; simp [hj.2]
    · exact absurd ⟨i, j, e, hx, hj.1⟩ hno

/-- Closed and calm for one clause. -/
def ClauseGood (D : Clause W) (X : Set (Literal W)) : Prop :=
  (∀ l ∈ D, (∀ l' ∈ D, l' ≠ l → negLit l' ∈ X) → l ∈ X) ∧ (∃ l ∈ D, negLit l ∉ X)

/-- Trusted per-clause check of clause masks `c` against witness `U`. -/
def clauseP (U c : ℕ × ℕ) : Bool :=
  let fp := freeM c.1 U.2
  let fn := freeM c.2 U.1
  bnz (Nat.lor fp fn) &&
  (bnz (Nat.land fp U.1) || bnz (Nat.land fn U.2) || bnz (Nat.land fp (fp - 1)) ||
    bnz (Nat.land fn (fn - 1)) || (bnz fp && bnz fn))

theorem clauseP_sound (iv : W → ℕ) (d : List (Literal W)) (U : ℕ × ℕ)
    (h : clauseP U (mP iv d, mN iv d) = true) : ClauseGood d.toFinset (denP iv U) := by
  have freeLit : ∀ i,
      ((freeM (mP iv d) U.2).testBit i = true →
        ∃ l ∈ d, l.2 = true ∧ iv l.1 = i ∧ negLit l ∉ denP iv U) ∧
      ((freeM (mN iv d) U.1).testBit i = true →
        ∃ l ∈ d, l.2 = false ∧ iv l.1 = i ∧ negLit l ∉ denP iv U) := by
    intro i
    constructor
    · intro hf
      rw [freeM_testBit, Bool.and_eq_true, mP_testBit] at hf
      obtain ⟨⟨l, hl, hp, hi⟩, hn⟩ := hf
      refine ⟨l, hl, hp, hi, ?_⟩
      simp only [denP, negLit, Set.mem_setOf_eq, hp, Bool.not_true, cond_false, hi]
      simpa using hn
    · intro hf
      rw [freeM_testBit, Bool.and_eq_true, mN_testBit] at hf
      obtain ⟨⟨l, hl, hp, hi⟩, hn⟩ := hf
      refine ⟨l, hl, hp, hi, ?_⟩
      simp only [denP, negLit, Set.mem_setOf_eq, hp, Bool.not_false, cond_true, hi]
      simpa using hn
  simp only [clauseP, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hcalm, hcl⟩ := h
  constructor
  · intro l hl hforce
    have bad : ∀ l' ∈ d, negLit l' ∉ denP iv U → l' = l := by
      intro l' hl' hfree
      by_contra ne
      exact hfree (hforce l' (List.mem_toFinset.mpr hl') ne)
    rcases hcl with ((((cA | cB) | cC) | cD) | ⟨cE1, cE2⟩)
    · have nz := bnz_sound cA
      rw [land_eq] at nz
      obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero nz
      rw [Nat.testBit_and, Bool.and_eq_true] at hi
      obtain ⟨l', hl'd, hp, hiv, hfree⟩ := (freeLit i).1 hi.1
      have e := bad l' hl'd hfree
      subst e
      show (bif l'.2 then U.1 else U.2).testBit (iv l'.1) = true
      rw [hp, hiv]; exact hi.2
    · have nz := bnz_sound cB
      rw [land_eq] at nz
      obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero nz
      rw [Nat.testBit_and, Bool.and_eq_true] at hi
      obtain ⟨l', hl'd, hp, hiv, hfree⟩ := (freeLit i).2 hi.1
      have e := bad l' hl'd hfree
      subst e
      show (bif l'.2 then U.1 else U.2).testBit (iv l'.1) = true
      rw [hp, hiv]; exact hi.2
    · have nz := bnz_sound cC
      rw [land_eq] at nz
      obtain ⟨i, j, ne, hi, hj⟩ := two_bits nz
      obtain ⟨a, ha, -, hia, fa⟩ := (freeLit i).1 hi
      obtain ⟨b, hb, -, hjb, fb⟩ := (freeLit j).1 hj
      have ea := bad a ha fa
      have eb := bad b hb fb
      exact absurd (hia.symm.trans (by rw [ea, ← eb, hjb])) ne
    · have nz := bnz_sound cD
      rw [land_eq] at nz
      obtain ⟨i, j, ne, hi, hj⟩ := two_bits nz
      obtain ⟨a, ha, -, hia, fa⟩ := (freeLit i).2 hi
      obtain ⟨b, hb, -, hjb, fb⟩ := (freeLit j).2 hj
      have ea := bad a ha fa
      have eb := bad b hb fb
      exact absurd (hia.symm.trans (by rw [ea, ← eb, hjb])) ne
    · obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero (bnz_sound cE1)
      obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero (bnz_sound cE2)
      obtain ⟨a, ha, pa, -, fa⟩ := (freeLit i).1 hi
      obtain ⟨b, hb, pb, -, fb⟩ := (freeLit j).2 hj
      have ea := bad a ha fa
      have eb := bad b hb fb
      rw [ea] at pa; rw [eb] at pb
      rw [pa] at pb; exact absurd pb (by decide)
  · have nz := bnz_sound hcalm
    rw [lor_eq] at nz
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero nz
    rw [Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with hi | hi
    · obtain ⟨l, hl, -, -, hfree⟩ := (freeLit i).1 hi
      exact ⟨l, List.mem_toFinset.mpr hl, hfree⟩
    · obtain ⟨l, hl, -, -, hfree⟩ := (freeLit i).2 hi
      exact ⟨l, List.mem_toFinset.mpr hl, hfree⟩

/-- A level-0 witness from mask inclusion, consistency and per-clause facts. -/
theorem rob0_of_goods {G : Set (Clause W)} (iv : W → ℕ) (S U : ℕ × ℕ)
    (h1 : bsub S.1 U.1 = true) (h2 : bsub S.2 U.2 = true) (hc : bdisj U.1 U.2 = true)
    (hG : ∀ D ∈ G, ClauseGood D (denP iv U)) : RobS G 0 (denP iv S) := by
  refine ⟨denP iv U, ?_, fun D hD => (hG D hD).1, fun D hD => (hG D hD).2, ?_⟩
  · rintro ⟨v, b⟩ hl
    simp only [denP, Set.mem_setOf_eq] at hl ⊢
    cases b
    · exact bsub_sound h2 _ hl
    · exact bsub_sound h1 _ hl
  · rintro ⟨v, b⟩ hl hnl
    simp only [denP, negLit, Set.mem_setOf_eq] at hl hnl
    cases b
    · exact bdisj_sound hc (iv v) ⟨hnl, hl⟩
    · exact bdisj_sound hc (iv v) ⟨hl, hnl⟩

/-- Trusted check that `M` falsifies every literal of clause masks `c`. -/
def falsB (M c : ℕ × ℕ) : Bool := bsub c.1 M.2 && bsub c.2 M.1

theorem falsB_sound (iv : W → ℕ) (d : List (Literal W)) (M : ℕ × ℕ)
    (h : falsB M (mP iv d, mN iv d) = true) : ∀ l ∈ d.toFinset, negLit l ∈ denP iv M := by
  simp only [falsB, Bool.and_eq_true] at h
  rintro ⟨v, b⟩ hl
  have hl' := List.mem_toFinset.mp hl
  simp only [denP, negLit, Set.mem_setOf_eq]
  cases b
  · exact bsub_sound h.2 _ ((mN_testBit iv d _).2 ⟨_, hl', rfl, rfl⟩)
  · exact bsub_sound h.1 _ ((mP_testBit iv d _).2 ⟨_, hl', rfl, rfl⟩)

/-- Enumerate all sets of at most `k` added negative literals over the index list.
`leaf` is the trusted check; `step` only proposes hints and is untrusted. -/
def enum (leaf : ℕ × ℕ → ℕ × ℕ → Bool) (step : ℕ × ℕ → ℕ → ℕ × ℕ) :
    List ℕ → ℕ → ℕ × ℕ → ℕ × ℕ → Bool
  | [], _, S, H => leaf S H
  | v :: vs, k, S, H =>
    match k with
    | 0 => leaf S H
    | k+1 => enum leaf step vs (k+1) S H &&
        enum leaf step vs k (S.1, Nat.lor S.2 (Nat.shiftLeft 1 v)) (step H v)

/-- Every choice `V ⊆ L`, `|V| ≤ k`, of negated variables yields a mask satisfying `P`. -/
def Covered (iv : W → ℕ) (P : ℕ × ℕ → Prop) (L : List W) (k : ℕ) (S : ℕ × ℕ) : Prop :=
  ∀ V : Finset W, (∀ v ∈ V, v ∈ L) → V.card ≤ k →
    ∃ M, P M ∧ M.1 = S.1 ∧
      ∀ i, M.2.testBit i = true ↔ (S.2.testBit i = true ∨ ∃ v ∈ V, iv v = i)

theorem covered_base (iv : W → ℕ) (P : ℕ × ℕ → Prop) (L : List W) (k : ℕ) (S : ℕ × ℕ)
    (hP : P S) (hk : k = 0 ∨ L = []) : Covered iv P L k S := by
  intro V hV hc
  have hV0 : V = ∅ := by
    rcases hk with rfl | rfl
    · exact Finset.card_eq_zero.mp (by omega)
    · ext v
      simp only [Finset.notMem_empty, iff_false]
      intro hv
      simpa using hV v hv
  subst hV0
  exact ⟨S, hP, rfl, fun i => by simp⟩

theorem covered_cons (iv : W → ℕ) (P : ℕ × ℕ → Prop) (v : W) (vs : List W) (k : ℕ)
    (S S' : ℕ × ℕ) (hS' : S' = (S.1, Nat.lor S.2 (Nat.shiftLeft 1 (iv v))))
    (h1 : Covered iv P vs (k+1) S) (h2 : Covered iv P vs k S') :
    Covered iv P (v :: vs) (k+1) S := by
  intro V hV hc
  by_cases hv : v ∈ V
  · obtain ⟨M, hP, hM1, hM2⟩ := h2 (V.erase v)
      (fun w hw => by
        have hne := Finset.ne_of_mem_erase hw
        rcases List.mem_cons.mp (hV w (Finset.mem_of_mem_erase hw)) with e | e
        · exact absurd e hne
        · exact e)
      (by rw [Finset.card_erase_of_mem hv]; omega)
    refine ⟨M, hP, by rw [hM1, hS'], fun i => ?_⟩
    rw [hM2 i, hS']
    simp only [lor_eq, Nat.testBit_or, Bool.or_eq_true, shl_eq, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro ((h | h) | ⟨w, hw, e⟩)
      · exact Or.inl h
      · exact Or.inr ⟨v, hv, h⟩
      · exact Or.inr ⟨w, Finset.mem_of_mem_erase hw, e⟩
    · rintro (h | ⟨w, hw, e⟩)
      · exact Or.inl (Or.inl h)
      · by_cases hwv : w = v
        · subst hwv; exact Or.inl (Or.inr e)
        · exact Or.inr ⟨w, Finset.mem_erase.mpr ⟨hwv, hw⟩, e⟩
  · exact h1 V (fun w hw => by
      rcases List.mem_cons.mp (hV w hw) with e | e
      · exact absurd (e ▸ hw) hv
      · exact e) hc

theorem covered_of_enum (iv : W → ℕ) (leaf : ℕ × ℕ → ℕ × ℕ → Bool)
    (step : ℕ × ℕ → ℕ → ℕ × ℕ) :
    ∀ (L : List W) (k : ℕ) (S H : ℕ × ℕ), enum leaf step (L.map iv) k S H = true →
      Covered iv (fun M => ∃ H, leaf M H = true) L k S := by
  intro L
  induction L with
  | nil =>
    intro k S H h
    simp only [List.map_nil, enum] at h
    exact covered_base iv _ [] k S ⟨H, h⟩ (Or.inr rfl)
  | cons v vs ih =>
    intro k S H h
    cases k with
    | zero =>
      simp only [List.map_cons, enum] at h
      exact covered_base iv _ _ 0 S ⟨H, h⟩ (Or.inl rfl)
    | succ k =>
      simp only [List.map_cons, enum, Bool.and_eq_true] at h
      exact covered_cons iv _ v vs k S _ rfl (ih (k+1) S H h.1) (ih k _ _ h.2)

end MaskGeneric

end PEqualNP.Outside.L_pcx_726
