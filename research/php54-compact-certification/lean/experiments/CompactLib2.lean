import CompactLib

/-!
Independent compression study (Claude), 2026-12-02. PROTOTYPE v2, not a submission.
Positive/negative variable-mask witness checker, incremental closure hints,
and one shared enumeration for PHP(5,4) and several extra clauses.
Only `rob0P` (the witness check) is trusted; `closeP` is an untrusted proposer.
-/

namespace PEqualNP.Outside.L_pcx_726

open PEqualNP.ProofComplexity PEqualNP.Search

section PairMasks
variable {W : Type} [DecidableEq W]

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

/-- Free (not falsified) part of a clause mask. -/
def freeM (d u : ℕ) : ℕ := d ^^^ (d &&& u)

theorem freeM_testBit (d u i : ℕ) : (freeM d u).testBit i = (d.testBit i && !u.testBit i) := by
  simp only [freeM, Nat.testBit_xor, Nat.testBit_and]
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

/-- Trusted per-clause check for a clause (dp, dn) against witness U. -/
def clauseP (U : ℕ × ℕ) (c : ℕ × ℕ) : Bool :=
  let fp := freeM c.1 U.2
  let fn := freeM c.2 U.1
  (fp ||| fn != 0) &&
  ((fp &&& U.1 != 0) || (fn &&& U.2 != 0) || (fp &&& (fp - 1) != 0) ||
    (fn &&& (fn - 1) != 0) || ((fp != 0) && (fn != 0)))

/-- Trusted level-0 witness check. -/
def rob0P (G : List (ℕ × ℕ)) (S U : ℕ × ℕ) : Bool :=
  (S.1 &&& U.1 == S.1) && (S.2 &&& U.2 == S.2) && (U.1 &&& U.2 == 0) && G.all (clauseP U)

/-- Untrusted unit-propagation pass and closure proposer. -/
def unitP (G : List (ℕ × ℕ)) (U : ℕ × ℕ) : ℕ × ℕ :=
  G.foldl (fun U c =>
    let fp := freeM c.1 U.2
    let fn := freeM c.2 U.1
    bif (fn == 0) && (fp != 0) && (fp &&& (fp - 1) == 0) then (U.1 ||| fp, U.2)
    else bif (fp == 0) && (fn != 0) && (fn &&& (fn - 1) == 0) then (U.1, U.2 ||| fn)
    else U) U

def closeP (G : List (ℕ × ℕ)) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, U => U
  | f+1, U =>
    let V := unitP G U
    bif (V.1 == U.1) && (V.2 == U.2) then U else closeP G f V

theorem ne_zero_of_bne {x : ℕ} (h : (x != 0) = true) : x ≠ 0 := by simpa using h

theorem rob0P_sound {G : Set (Clause W)} (iv : W → ℕ)
    (GLs : List (List (Literal W))) (hsub : ∀ D ∈ G, ∃ d ∈ GLs, D = d.toFinset)
    (Gm : List (ℕ × ℕ)) (hGm : Gm = GLs.map (fun d => (mP iv d, mN iv d))) (S U : ℕ × ℕ)
    (h : rob0P Gm S U = true) : RobS G 0 (denP iv S) := by
  simp only [rob0P, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, hcons⟩, hall⟩ := h
  rw [List.all_eq_true] at hall
  -- membership of a literal in the witness
  have memU : ∀ l : Literal W, l ∈ denP iv U ↔
      (bif l.2 then U.1 else U.2).testBit (iv l.1) = true := fun l => Iff.rfl
  -- a literal of d that is not falsified
  have freeLit : ∀ d : List (Literal W), ∀ i,
      ((freeM (mP iv d) U.2).testBit i = true →
        ∃ l ∈ d, l.2 = true ∧ iv l.1 = i ∧ negLit l ∉ denP iv U) ∧
      ((freeM (mN iv d) U.1).testBit i = true →
        ∃ l ∈ d, l.2 = false ∧ iv l.1 = i ∧ negLit l ∉ denP iv U) := by
    intro d i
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
  have clause : ∀ d ∈ GLs, clauseP U (mP iv d, mN iv d) = true := by
    intro d hd; apply hall; rw [hGm]; exact List.mem_map_of_mem hd
  refine ⟨denP iv U, ?_, ?_, ?_, ?_⟩
  · -- assumptions included
    intro l hl
    simp only [denP, Set.mem_setOf_eq] at hl ⊢
    rcases l with ⟨v, b⟩
    cases b
    · have e := congrArg (fun x => x.testBit (iv v)) h2
      simp only [Nat.testBit_and] at e
      simp only [cond_false] at hl ⊢
      rw [hl] at e; simpa using e
    · have e := congrArg (fun x => x.testBit (iv v)) h1
      simp only [Nat.testBit_and] at e
      simp only [cond_true] at hl ⊢
      rw [hl] at e; simpa using e
  · -- closed
    intro D hD l hl hforce
    obtain ⟨d, hd, rfl⟩ := hsub D hD
    have hl' : l ∈ d := List.mem_toFinset.mp hl
    have bad : ∀ l' ∈ d, negLit l' ∉ denP iv U → l' = l := by
      intro l' hl' hfree
      by_contra ne
      exact hfree (hforce l' (List.mem_toFinset.mpr hl') ne)
    have c := clause d hd
    simp only [clauseP, Bool.and_eq_true, Bool.or_eq_true] at c
    obtain ⟨_, ((((cA | cB) | cC) | cD) | ⟨cE1, cE2⟩)⟩ := c
    · obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero (ne_zero_of_bne cA)
      rw [Nat.testBit_and, Bool.and_eq_true] at hi
      obtain ⟨l', hl'd, hp, hiv, hfree⟩ := (freeLit d i).1 hi.1
      have e := bad l' hl'd hfree
      subst e
      show (bif l'.2 then U.1 else U.2).testBit (iv l'.1) = true
      rw [hp, hiv]; exact hi.2
    · obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero (ne_zero_of_bne cB)
      rw [Nat.testBit_and, Bool.and_eq_true] at hi
      obtain ⟨l', hl'd, hp, hiv, hfree⟩ := (freeLit d i).2 hi.1
      have e := bad l' hl'd hfree
      subst e
      show (bif l'.2 then U.1 else U.2).testBit (iv l'.1) = true
      rw [hp, hiv]; exact hi.2
    · obtain ⟨i, j, ne, hi, hj⟩ := two_bits (ne_zero_of_bne cC)
      obtain ⟨a, ha, -, hia, fa⟩ := (freeLit d i).1 hi
      obtain ⟨b, hb, -, hjb, fb⟩ := (freeLit d j).1 hj
      have ea := bad a ha fa
      have eb := bad b hb fb
      exact absurd (hia.symm.trans (by rw [ea, ← eb, hjb])) ne
    · obtain ⟨i, j, ne, hi, hj⟩ := two_bits (ne_zero_of_bne cD)
      obtain ⟨a, ha, -, hia, fa⟩ := (freeLit d i).2 hi
      obtain ⟨b, hb, -, hjb, fb⟩ := (freeLit d j).2 hj
      have ea := bad a ha fa
      have eb := bad b hb fb
      exact absurd (hia.symm.trans (by rw [ea, ← eb, hjb])) ne
    · obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero (ne_zero_of_bne cE1)
      obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero (ne_zero_of_bne cE2)
      obtain ⟨a, ha, pa, -, fa⟩ := (freeLit d i).1 hi
      obtain ⟨b, hb, pb, -, fb⟩ := (freeLit d j).2 hj
      have ea := bad a ha fa
      have eb := bad b hb fb
      rw [ea] at pa; rw [eb] at pb
      rw [pa] at pb; exact absurd pb (by decide)
  · -- calm
    intro D hD
    obtain ⟨d, hd, rfl⟩ := hsub D hD
    have c := clause d hd
    simp only [clauseP, Bool.and_eq_true] at c
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero (ne_zero_of_bne c.1)
    rw [Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with hi | hi
    · obtain ⟨l, hl, -, -, hfree⟩ := (freeLit d i).1 hi
      exact ⟨l, List.mem_toFinset.mpr hl, hfree⟩
    · obtain ⟨l, hl, -, -, hfree⟩ := (freeLit d i).2 hi
      exact ⟨l, List.mem_toFinset.mpr hl, hfree⟩
  · -- consistent
    intro l hl hnl
    have e := congrArg (fun x => x.testBit (iv l.1)) hcons
    simp only [Nat.testBit_and, Nat.zero_testBit] at e
    rcases l with ⟨v, b⟩
    simp only [denP, negLit, Set.mem_setOf_eq] at hl hnl
    cases b
    · simp only [cond_false, Bool.not_false, cond_true] at hl hnl
      rw [hl, hnl] at e; exact absurd e (by decide)
    · simp only [cond_true, Bool.not_true, cond_false] at hl hnl
      rw [hl, hnl] at e; exact absurd e (by decide)

/-- Leaf check: witness for the base list and, for each extra clause, either
the same witness or a recomputed one for that extended list. -/
def leafOK (G X : List (ℕ × ℕ)) (S U : ℕ × ℕ) : Bool :=
  rob0P G S U && X.all (fun c => clauseP U c || rob0P (c :: G) S (closeP (c :: G) 24 S))

/-- Shared enumeration of at most `k` added negative literals (variable indices). -/
def allSubP (G X : List (ℕ × ℕ)) : List ℕ → ℕ → ℕ × ℕ → ℕ × ℕ → Bool
  | [], _, S, H => leafOK G X S (closeP G 24 H)
  | v :: vs, k, S, H =>
    match k with
    | 0 => leafOK G X S (closeP G 24 H)
    | k+1 => allSubP G X vs (k+1) S H &&
        allSubP G X vs k (S.1, S.2 ||| (1 <<< v)) (closeP G 24 (H.1, H.2 ||| (1 <<< v)))

theorem rob0P_mono {G : Set (Clause W)} {S T : Set (Literal W)} (h : S ⊆ T)
    (r : RobS G 0 T) : RobS G 0 S := rob0_mono h r

theorem allSubP_sound {G' : Set (Clause W)} (iv : W → ℕ) (G X : List (ℕ × ℕ))
    (leaf : ∀ S U, leafOK G X S U = true → RobS G' 0 (denP iv S)) :
    ∀ (L : List W) (k : ℕ) (S H : ℕ × ℕ), allSubP G X (L.map iv) k S H = true →
      ∀ T : List W, (∀ x ∈ T, x ∈ L) → T.length ≤ k →
        RobS G' 0 (denP iv S ∪ {l | l.2 = false ∧ l.1 ∈ T}) := by
  intro L
  induction L with
  | nil =>
    intro k S H h T hT _
    have empty : {l : Literal W | l.2 = false ∧ l.1 ∈ T} = ∅ := by
      ext l
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hx; simpa using hT _ hx
    rw [empty, Set.union_empty]
    exact leaf S _ h
  | cons y ys ih =>
    intro k S H h T hT hl
    cases k with
    | zero =>
      have nil : T = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst nil
      have same : denP iv S ∪ {l : Literal W | l.2 = false ∧ l.1 ∈ ([] : List W)} = denP iv S := by
        ext l; simp
      rw [same]
      exact leaf S _ h
    | succ k =>
      simp only [List.map_cons, allSubP, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      classical
      by_cases hy : y ∈ T
      · have sub : ∀ x ∈ T.filter (fun x => x ≠ y), x ∈ ys := by
          intro x hx
          rw [List.mem_filter] at hx
          have ne : x ≠ y := by simpa using hx.2
          rcases List.mem_cons.mp (hT x hx.1) with e | e
          · exact absurd e ne
          · exact e
        have shorter : (T.filter (fun x => x ≠ y)).length < T.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨y, hy, by simp⟩
        have r := ih k _ _ h2 (T.filter (fun x => x ≠ y)) sub (by omega)
        apply rob0P_mono _ r
        rintro ⟨v, b⟩ hx
        rcases hx with hx | ⟨hb, hv⟩
        · left
          simp only [denP, Set.mem_setOf_eq] at hx ⊢
          cases b
          · simp only [cond_false] at hx ⊢; exact testBit_or_left hx
          · simpa using hx
        · simp only at hb hv
          subst hb
          by_cases e : v = y
          · subst e; left
            simp only [denP, Set.mem_setOf_eq, cond_false]
            exact testBit_or_shift_self _ _
          · right
            exact ⟨rfl, List.mem_filter.mpr ⟨hv, by simpa using e⟩⟩
      · refine ih (k+1) S H h1 T ?_ hl
        intro x hx
        rcases List.mem_cons.mp (hT x hx) with e | e
        · exact absurd (e ▸ hx) hy
        · exact e

theorem leaf_base {G X : List (ℕ × ℕ)} {S U : ℕ × ℕ} (h : leafOK G X S U = true) :
    rob0P G S U = true := by
  simp only [leafOK, Bool.and_eq_true] at h; exact h.1

theorem leaf_extra {G X : List (ℕ × ℕ)} {S U : ℕ × ℕ} (h : leafOK G X S U = true)
    {c : ℕ × ℕ} (hc : c ∈ X) : ∃ U', rob0P (c :: G) S U' = true := by
  simp only [leafOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
  rcases h.2 c hc with e | e
  · refine ⟨U, ?_⟩
    have b := h.1
    simp only [rob0P, Bool.and_eq_true, List.all_cons] at b ⊢
    exact ⟨b.1, e, b.2⟩
  · exact ⟨_, e⟩

end PairMasks

section Instance54

def iv54 (v : Fin 5 × Fin 4) : ℕ := 4 * v.1.val + v.2.val

def phpM : List (ℕ × ℕ) :=
  [(15,0),(240,0),(3840,0),(61440,0),(983040,0),(0,17),(0,34),(0,68),(0,136),(0,257),(0,514),
   (0,1028),(0,2056),(0,4097),(0,8194),(0,16388),(0,32776),(0,65537),(0,131074),(0,262148),
   (0,524296),(0,272),(0,544),(0,1088),(0,2176),(0,4112),(0,8224),(0,16448),(0,32896),
   (0,65552),(0,131104),(0,262208),(0,524416),(0,4352),(0,8704),(0,17408),(0,34816),(0,65792),
   (0,131584),(0,263168),(0,526336),(0,69632),(0,139264),(0,278528),(0,557056)]

theorem phpM_eq : phpM = (phpLL 5 4).map (fun d => (mP iv54 d, mN iv54 d)) := by decide +kernel

def vars54 : List (Fin 5 × Fin 4) :=
  (List.ofFn (fun i : Fin 5 => List.ofFn (fun j : Fin 4 => (i, j)))).flatten

def varIdx : List ℕ := List.range 20

theorem varIdx_eq : varIdx = vars54.map iv54 := by decide +kernel

theorem vars54_cover : ∀ m : Literal (Fin 5 × Fin 4),
    m ∈ vars54.map (fun v => (v, false)) ∨ negLit m ∈ vars54.map (fun v => (v, false)) := by
  decide +kernel

theorem denP_zero : denP iv54 (0, 0) = (∅ : Set (Literal (Fin 5 × Fin 4))) := by
  ext l; simp [denP]

/-- From one shared enumeration: depth-k robustness of a target formula. -/
theorem rob_of_shared {G' : Set (Clause (Fin 5 × Fin 4))} (X : List (ℕ × ℕ)) (k : ℕ)
    (leaf : ∀ S U, leafOK phpM X S U = true → RobS G' 0 (denP iv54 S))
    (chk : allSubP phpM X varIdx k (0, 0) (0, 0) = true) : RobS G' k ∅ := by
  apply rob_of_defaults _ vars54_cover k ∅
  intro T hT hl
  rw [varIdx_eq] at chk
  have hT' : ∀ x ∈ T.map Prod.fst, x ∈ vars54 := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (hT l hl)
    exact hv
  have r := allSubP_sound iv54 phpM X leaf vars54 k (0, 0) (0, 0) chk (T.map Prod.fst) hT'
    (by simpa using hl)
  rw [denP_zero] at r
  apply rob0_mono _ r
  intro l hl'
  rcases hl' with hl' | hl'
  · exact absurd hl' (by simp)
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (hT l hl')
    exact Or.inr ⟨rfl, List.mem_map.mpr ⟨_, hl', rfl⟩⟩

theorem rob_php_shared (X : List (ℕ × ℕ)) (k : ℕ)
    (chk : allSubP phpM X varIdx k (0, 0) (0, 0) = true) : RobS (PHP 5 4) k ∅ :=
  rob_of_shared X k (fun S U h => rob0P_sound iv54 _ (php_sub 5 4) _ phpM_eq S U (leaf_base h)) chk

theorem rob_insert_shared (X : List (ℕ × ℕ)) (k : ℕ) (C : Clause (Fin 5 × Fin 4))
    (cL : List (Literal (Fin 5 × Fin 4))) (hC : C = cL.toFinset)
    (c : ℕ × ℕ) (hc : c = (mP iv54 cL, mN iv54 cL)) (mem : c ∈ X)
    (chk : allSubP phpM X varIdx k (0, 0) (0, 0) = true) : RobS (insert C (PHP 5 4)) k ∅ := by
  apply rob_of_shared X k _ chk
  intro S U h
  obtain ⟨U', h'⟩ := leaf_extra h mem
  have hsub : ∀ D ∈ insert C (PHP 5 4), ∃ d ∈ cL :: phpLL 5 4, D = d.toFinset := by
    rintro D (rfl | hD)
    · exact ⟨cL, List.mem_cons_self .., hC⟩
    · obtain ⟨d, hd, e⟩ := php_sub 5 4 D hD
      exact ⟨d, List.mem_cons_of_mem _ hd, e⟩
  have hGm : c :: phpM = (cL :: phpLL 5 4).map (fun d => (mP iv54 d, mN iv54 d)) := by
    rw [List.map_cons, ← hc, ← phpM_eq]
  exact rob0P_sound iv54 _ hsub _ hGm S U' h'

end Instance54

end PEqualNP.Outside.L_pcx_726
