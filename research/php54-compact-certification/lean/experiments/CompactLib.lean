import RobDefs

/-!
Independent compression study (Claude), 2026-12-02. PROTOTYPE, not a submission.

`Closed`, `Calm`, `Cons`, `RobS` are copied verbatim from the generic robustness
theory of maximedelboo's L_meta_9208 (PR #14596), as reused in the released
proof. Everything else in this file is new: a default-literal robustness lemma
and a bitmask witness checker whose soundness is proved here.
-/

namespace PEqualNP.Outside.L_pcx_726

open PEqualNP.ProofComplexity PEqualNP.Search


section Masks
variable {W : Type} [DecidableEq W]

/-- The literal set denoted by a bitmask under a literal index map. -/
def den (ix : Literal W → ℕ) (U : ℕ) : Set (Literal W) := {l | U.testBit (ix l) = true}

def clauseOK (U : ℕ) (d : List ℕ) : Bool :=
  d.any (fun i => !U.testBit (i ^^^ 1)) &&
  d.all (fun i => U.testBit i || d.any (fun j => j != i && !U.testBit (j ^^^ 1)))

def consOK (nl U : ℕ) : Bool :=
  (List.range nl).all (fun i => !(U.testBit i && U.testBit (i ^^^ 1)))

/-- Untrusted witness proposer: one unit-propagation pass. -/
def unitPass (G : List (List ℕ)) (U : ℕ) : ℕ :=
  G.foldl (fun U d =>
    match d.filter (fun i => !U.testBit (i ^^^ 1)) with
    | [i] => U ||| (1 <<< i)
    | _ => U) U

def close (G : List (List ℕ)) : ℕ → ℕ → ℕ
  | 0, U => U
  | f+1, U => if unitPass G U == U then U else close G f (unitPass G U)

/-- Trusted check of a proposed level-0 witness `U` for assumptions `S`. -/
def rob0U (nl : ℕ) (G : List (List ℕ)) (S U : ℕ) : Bool :=
  (S &&& U == S) && consOK nl U && G.all (clauseOK U)

def rob0check (nl : ℕ) (G : List (List ℕ)) (S : ℕ) : Bool :=
  rob0U nl G S (close G nl S)

/-- Checks every addition of at most `k` listed literals. -/
def allSub (nl : ℕ) (G : List (List ℕ)) : List ℕ → ℕ → ℕ → Bool
  | [], _, S => rob0check nl G S
  | i :: is, k, S =>
    match k with
    | 0 => rob0check nl G S
    | k+1 => allSub nl G is (k+1) S && allSub nl G is k (S ||| (1 <<< i))

theorem testBit_or_shift_self (S i : ℕ) : (S ||| (1 <<< i)).testBit i = true := by
  simp [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow_self]

theorem testBit_or_left {S x j : ℕ} (h : S.testBit j = true) : (S ||| x).testBit j = true := by
  simp [Nat.testBit_or, h]

theorem rob0U_sound {G : Set (Clause W)} (ix : Literal W → ℕ) (nl : ℕ)
    (hneg : ∀ l, ix (negLit l) = ix l ^^^ 1) (hlt : ∀ l, ix l < nl)
    (GLs : List (List (Literal W))) (hsub : ∀ D ∈ G, ∃ d ∈ GLs, D = d.toFinset)
    (Gi : List (List ℕ)) (hGi : Gi = GLs.map (List.map ix)) (S U : ℕ)
    (h : rob0U nl Gi S U = true) : RobS G 0 (den ix S) := by
  simp only [rob0U, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hS, hc⟩, hall⟩ := h
  rw [List.all_eq_true] at hall
  have clause : ∀ d ∈ GLs, clauseOK U (d.map ix) = true := by
    intro d hd; apply hall; rw [hGi]; exact List.mem_map_of_mem hd
  refine ⟨den ix U, ?_, ?_, ?_, ?_⟩
  · intro l hl
    have e := congrArg (fun x => x.testBit (ix l)) hS
    simp only [Nat.testBit_and] at e
    simp only [den, Set.mem_setOf_eq] at hl ⊢
    rw [hl] at e
    simpa using e
  · intro D hD l hl hforce
    obtain ⟨d, hd, rfl⟩ := hsub D hD
    have c := clause d hd
    simp only [clauseOK, Bool.and_eq_true, List.all_eq_true] at c
    have c2 := c.2 (ix l) (List.mem_map_of_mem (List.mem_toFinset.mp hl))
    simp only [Bool.or_eq_true, List.any_eq_true] at c2
    rcases c2 with c2 | ⟨j, hj, hj2⟩
    · exact c2
    · obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hj
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hj2
      have forced := hforce l' (List.mem_toFinset.mpr hl') (fun e => hj2.1 (e ▸ rfl))
      simp only [den, Set.mem_setOf_eq, hneg] at forced
      rw [hj2.2] at forced
      exact absurd forced (by decide)
  · intro D hD
    obtain ⟨d, hd, rfl⟩ := hsub D hD
    have c := clause d hd
    simp only [clauseOK, Bool.and_eq_true, List.any_eq_true] at c
    obtain ⟨i, hi, hi2⟩ := c.1
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hi
    refine ⟨l, List.mem_toFinset.mpr hl, ?_⟩
    simp only [den, Set.mem_setOf_eq, hneg]
    simpa using hi2
  · intro l hl hnl
    simp only [consOK, List.all_eq_true] at hc
    have c := hc (ix l) (List.mem_range.mpr (hlt l))
    simp only [den, Set.mem_setOf_eq, hneg] at hl hnl
    rw [hl, hnl] at c
    exact absurd c (by decide)

theorem allSub_sound {G : Set (Clause W)} (ix : Literal W → ℕ) (nl : ℕ)
    (hneg : ∀ l, ix (negLit l) = ix l ^^^ 1) (hlt : ∀ l, ix l < nl)
    (GLs : List (List (Literal W))) (hsub : ∀ D ∈ G, ∃ d ∈ GLs, D = d.toFinset)
    (Gi : List (List ℕ)) (hGi : Gi = GLs.map (List.map ix)) :
    ∀ (L : List (Literal W)) (k S : ℕ), allSub nl Gi (L.map ix) k S = true →
      ∀ T : List (Literal W), (∀ x ∈ T, x ∈ L) → T.length ≤ k →
        RobS G 0 (den ix S ∪ {x | x ∈ T}) := by
  intro L
  induction L with
  | nil =>
    intro k S h T hT _
    have empty : {x | x ∈ T} = (∅ : Set (Literal W)) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      simpa using hT x hx
    rw [empty, Set.union_empty]
    exact rob0U_sound ix nl hneg hlt GLs hsub Gi hGi S _ h
  | cons y ys ih =>
    intro k S h T hT hl
    cases k with
    | zero =>
      have nil : T = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst nil
      have same : den ix S ∪ {x | x ∈ ([] : List (Literal W))} = den ix S := by ext x; simp
      rw [same]
      exact rob0U_sound ix nl hneg hlt GLs hsub Gi hGi S _ h
    | succ k =>
      simp only [List.map_cons, allSub, Bool.and_eq_true] at h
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
        have r := ih k (S ||| (1 <<< ix y)) h2 (T.filter (fun x => x ≠ y)) sub (by omega)
        apply rob0_mono _ r
        intro x hx
        rcases hx with hx | hx
        · left; exact testBit_or_left hx
        · by_cases e : x = y
          · subst e; left; exact testBit_or_shift_self S (ix x)
          · right
            simp only [Set.mem_setOf_eq, List.mem_filter] at hx ⊢
            exact ⟨hx, by simpa using e⟩
      · refine ih (k+1) S h1 T ?_ hl
        intro x hx
        rcases List.mem_cons.mp (hT x hx) with e | e
        · exact absurd (e ▸ hx) hy
        · exact e

end Masks

section Pigeonhole

/-- Clause lists for PHP: rows, then collisions with first pigeon smaller. -/
def phpLL (m n : ℕ) : List (List (Literal (Fin m × Fin n))) :=
  List.ofFn (fun i : Fin m => List.ofFn (fun j : Fin n => ((i, j), true))) ++
  (List.ofFn (fun i : Fin m => (List.ofFn (fun r : Fin m =>
    (List.ofFn (fun j : Fin n =>
      if i < r then [[((i, j), false), ((r, j), false)]] else [])).flatten)).flatten)).flatten

theorem php_sub (m n : ℕ) : ∀ D ∈ PHP m n, ∃ d ∈ phpLL m n, D = d.toFinset := by
  rintro D (⟨i, rfl⟩ | ⟨i, i', j, hne, rfl⟩)
  · refine ⟨List.ofFn (fun j : Fin n => ((i, j), true)), ?_, ?_⟩
    · simp only [phpLL, List.mem_append, List.mem_ofFn]
      exact Or.inl ⟨i, rfl⟩
    · ext x; simp [List.mem_ofFn, eq_comm]
  · rcases lt_or_gt_of_ne hne with lt | gt
    · refine ⟨[((i, j), false), ((i', j), false)], ?_, ?_⟩
      · simp only [phpLL, List.mem_append, List.mem_flatten, List.mem_ofFn]
        right
        refine ⟨_, ⟨i, rfl⟩, ?_⟩
        rw [List.mem_flatten]; refine ⟨_, by simp only [List.mem_ofFn]; exact ⟨i', rfl⟩, ?_⟩
        rw [List.mem_flatten]; refine ⟨_, by simp only [List.mem_ofFn]; exact ⟨j, rfl⟩, ?_⟩
        simp [lt]
      · ext x; simp
    · refine ⟨[((i', j), false), ((i, j), false)], ?_, ?_⟩
      · simp only [phpLL, List.mem_append, List.mem_flatten, List.mem_ofFn]
        right
        refine ⟨_, ⟨i', rfl⟩, ?_⟩
        rw [List.mem_flatten]; refine ⟨_, by simp only [List.mem_ofFn]; exact ⟨i, rfl⟩, ?_⟩
        rw [List.mem_flatten]; refine ⟨_, by simp only [List.mem_ofFn]; exact ⟨j, rfl⟩, ?_⟩
        simp [gt]
      · ext x; simp [or_comm]

def ix54 (l : Literal (Fin 5 × Fin 4)) : ℕ :=
  2 * (4 * l.1.1.val + l.1.2.val) + (if l.2 then 0 else 1)

theorem ix54_neg : ∀ l : Literal (Fin 5 × Fin 4), ix54 (negLit l) = ix54 l ^^^ 1 := by
  decide +kernel

theorem ix54_lt : ∀ l : Literal (Fin 5 × Fin 4), ix54 l < 40 := by
  decide +kernel

def phpIdx : List (List ℕ) :=
  [[0,2,4,6],[8,10,12,14],[16,18,20,22],[24,26,28,30],[32,34,36,38],[1,9],[3,11],[5,13],
   [7,15],[1,17],[3,19],[5,21],[7,23],[1,25],[3,27],[5,29],[7,31],[1,33],[3,35],[5,37],[7,39],
   [9,17],[11,19],[13,21],[15,23],[9,25],[11,27],[13,29],[15,31],[9,33],[11,35],[13,37],
   [15,39],[17,25],[19,27],[21,29],[23,31],[17,33],[19,35],[21,37],[23,39],[25,33],[27,35],
   [29,37],[31,39]]

theorem phpIdx_eq : phpIdx = (phpLL 5 4).map (List.map ix54) := by decide +kernel

def negL54 : List (Literal (Fin 5 × Fin 4)) :=
  (List.ofFn (fun i : Fin 5 => List.ofFn (fun j : Fin 4 => ((i, j), false)))).flatten

def negIdx : List ℕ := [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,35,37,39]

theorem negIdx_eq : negIdx = negL54.map ix54 := by decide +kernel

theorem negL54_cover : ∀ m : Literal (Fin 5 × Fin 4), m ∈ negL54 ∨ negLit m ∈ negL54 := by
  decide +kernel

/-- Robustness of PHP(5,4) plus one extra clause from a single kernel computation. -/
theorem rob_insert_of_check (k : ℕ) (C : Clause (Fin 5 × Fin 4))
    (cL : List (Literal (Fin 5 × Fin 4))) (hC : C = cL.toFinset)
    (ci : List ℕ) (hci : ci = cL.map ix54)
    (chk : allSub 40 (ci :: phpIdx) negIdx k 0 = true) :
    RobS (insert C (PHP 5 4)) k ∅ := by
  apply rob_of_defaults negL54 negL54_cover k ∅
  intro T hT hl
  have hsub : ∀ D ∈ insert C (PHP 5 4), ∃ d ∈ cL :: phpLL 5 4, D = d.toFinset := by
    rintro D (rfl | hD)
    · exact ⟨cL, List.mem_cons_self .., hC⟩
    · obtain ⟨d, hd, e⟩ := php_sub 5 4 D hD
      exact ⟨d, List.mem_cons_of_mem _ hd, e⟩
  have hGi : ci :: phpIdx = (cL :: phpLL 5 4).map (List.map ix54) := by
    rw [List.map_cons, ← hci, ← phpIdx_eq]
  rw [negIdx_eq] at chk
  have r := allSub_sound ix54 40 ix54_neg ix54_lt _ hsub _ hGi negL54 k 0 chk T hT hl
  have e : den ix54 0 = (∅ : Set (Literal (Fin 5 × Fin 4))) := by ext; simp [den]
  rwa [e] at r

theorem rob_php_of_check (k : ℕ) (chk : allSub 40 phpIdx negIdx k 0 = true) :
    RobS (PHP 5 4) k ∅ := by
  apply rob_of_defaults negL54 negL54_cover k ∅
  intro T hT hl
  rw [negIdx_eq] at chk
  have r := allSub_sound ix54 40 ix54_neg ix54_lt _ (php_sub 5 4) _ phpIdx_eq negL54 k 0 chk T hT hl
  have e : den ix54 0 = (∅ : Set (Literal (Fin 5 × Fin 4))) := by ext; simp [den]
  rwa [e] at r

end Pigeonhole

end PEqualNP.Outside.L_pcx_726
