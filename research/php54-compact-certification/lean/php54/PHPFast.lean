import MaskGeneric
import RCores

/-!
PHP(5,4)-specific fast checker (independent study, Claude, 2026-12-02).
Builds on the generic layers `RobDefs`, `RCores`, `MaskGeneric`; nothing generic here.

Variable index `iv54 (p, h) = 4p + h`; pigeons in one hole are 4 bit positions apart,
so all 40 collision clauses are checked with 4 shifted-mask tests (`collOK`).
Rows use the generic `clauseP`. `unitRows`/`colsProp`/`stepF` only propose witnesses.
-/

namespace PEqualNP.Outside.L_pcx_726

open PEqualNP.ProofComplexity PEqualNP.Search

section PHP54

def iv54 (v : Fin 5 × Fin 4) : ℕ := 4 * v.1.val + v.2.val

theorem iv54_inj : Function.Injective iv54 := by
  rintro ⟨p, h⟩ ⟨q, g⟩ e
  simp only [iv54] at e
  have := h.isLt; have := g.isLt
  have e1 : p.val = q.val := by omega
  have e2 : h.val = g.val := by omega
  exact Prod.ext (Fin.ext e1) (Fin.ext e2)

def rowLL : List (List (Literal (Fin 5 × Fin 4))) :=
  List.ofFn (fun i : Fin 5 => List.ofFn (fun j : Fin 4 => ((i, j), true)))

def rowsM : List (ℕ × ℕ) := [(15,0),(240,0),(3840,0),(61440,0),(983040,0)]

theorem rowsM_eq : rowsM = rowLL.map (fun d => (mP iv54 d, mN iv54 d)) := by decide +kernel

theorem row_mem (i : Fin 5) : ∃ d ∈ rowLL,
    Finset.univ.image (fun j : Fin 4 => ((i, j), true)) = d.toFinset := by
  refine ⟨List.ofFn (fun j : Fin 4 => ((i, j), true)), ?_, ?_⟩
  · simp only [rowLL, List.mem_ofFn]; exact ⟨i, rfl⟩
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_ofFn]

theorem rowLL_php : ∀ d ∈ rowLL, d.toFinset ∈ PHP 5 4 := by
  intro d hd
  simp only [rowLL, List.mem_ofFn] at hd
  obtain ⟨i, rfl⟩ := hd
  refine Or.inl ⟨i, ?_⟩
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_ofFn]

def M20 : ℕ := 1048575

theorem M20_bit : ∀ i, i < 20 → M20.testBit i = true := by decide +kernel

/-- Collision clauses for pigeons `s/4` apart: calm, and both closure directions. -/
def collOK (P N s : ℕ) : Bool :=
  bdisj P (Nat.shiftRight P s) && bsub (Nat.shiftRight P s) N &&
    bsub (Nat.land (Nat.shiftLeft P s) M20) N

/-- Trusted fast witness check for PHP(5,4). -/
def rob0F (S U : ℕ × ℕ) : Bool :=
  bsub S.1 U.1 && bsub S.2 U.2 && bdisj U.1 U.2 && rowsM.all (clauseP U) &&
    collOK U.1 U.2 4 && collOK U.1 U.2 8 && collOK U.1 U.2 12 && collOK U.1 U.2 16

theorem coll_good (U : ℕ × ℕ) (hc : ∀ s ∈ [4, 8, 12, 16], collOK U.1 U.2 s = true)
    (i i' : Fin 5) (j : Fin 4) (hlt : i < i') :
    ClauseGood ({((i, j), false), ((i', j), false)} : Clause (Fin 5 × Fin 4)) (denP iv54 U) := by
  have hlt' : i.val < i'.val := hlt
  have hi' := i'.isLt
  have hj := j.isLt
  have hb : iv54 (i', j) = 4 * (i'.val - i.val) + iv54 (i, j) := by simp only [iv54]; omega
  have hbound : 4 * (i'.val - i.val) + iv54 (i, j) < 20 := by simp only [iv54]; omega
  have hs : 4 * (i'.val - i.val) ∈ [4, 8, 12, 16] := by
    have : i'.val - i.val = 1 ∨ i'.val - i.val = 2 ∨ i'.val - i.val = 3 ∨ i'.val - i.val = 4 := by
      omega
    rcases this with h | h | h | h <;> simp [h]
  generalize 4 * (i'.val - i.val) = s at hb hbound hs
  generalize ha : iv54 (i, j) = a at hb hbound
  have c := hc s hs
  simp only [collOK, Bool.and_eq_true] at c
  obtain ⟨⟨c1, c2⟩, c3⟩ := c
  have calm : ¬ (U.1.testBit a = true ∧ U.1.testBit (s + a) = true) := by
    have := bdisj_sound c1 a
    rwa [shr_eq, Nat.testBit_shiftRight] at this
  have f1 : U.1.testBit (s + a) = true → U.2.testBit a = true := fun h =>
    bsub_sound c2 a (by rw [shr_eq, Nat.testBit_shiftRight]; exact h)
  have f2 : U.1.testBit a = true → U.2.testBit (s + a) = true := fun h =>
    bsub_sound c3 (s + a) (by
      rw [land_eq, shl_eq, Nat.testBit_and, Nat.testBit_shiftLeft, M20_bit (s + a) hbound]
      simp [h])
  have memA : ∀ b : Bool, ((i, j), b) ∈ denP iv54 U ↔
      (bif b then U.1 else U.2).testBit a = true := by
    intro b; simp only [denP, Set.mem_setOf_eq, ha]
  have memB : ∀ b : Bool, ((i', j), b) ∈ denP iv54 U ↔
      (bif b then U.1 else U.2).testBit (s + a) = true := by
    intro b; simp only [denP, Set.mem_setOf_eq, hb]
  have ne : ((i, j), false) ≠ ((i', j), false) := by
    intro e; simp at e; exact absurd (congrArg Fin.val e) (by omega)
  constructor
  · intro l hl hforce
    rcases Finset.mem_insert.mp hl with rfl | hl
    · have := hforce ((i', j), false) (by simp) (Ne.symm ne)
      simp only [negLit, Bool.not_false] at this
      rw [memB] at this
      rw [memA]; exact f1 this
    · rw [Finset.mem_singleton] at hl
      subst hl
      have := hforce ((i, j), false) (by simp) ne
      simp only [negLit, Bool.not_false] at this
      rw [memA] at this
      rw [memB]; exact f2 this
  · by_cases hA : U.1.testBit a = true
    · refine ⟨((i', j), false), by simp, ?_⟩
      simp only [negLit, Bool.not_false]
      rw [memB]
      exact fun hB => calm ⟨hA, hB⟩
    · refine ⟨((i, j), false), by simp, ?_⟩
      simp only [negLit, Bool.not_false]
      rw [memA]
      exact hA

theorem rob0F_sound (S U : ℕ × ℕ) (h : rob0F S U = true) :
    RobS (PHP 5 4) 0 (denP iv54 S) := by
  simp only [rob0F, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, c4⟩, c8⟩, c12⟩, c16⟩ := h
  apply rob0_of_goods iv54 S U h1 h2 h3
  rintro D (⟨i, rfl⟩ | ⟨i, i', j, hne, rfl⟩)
  · obtain ⟨d, hd, e⟩ := row_mem i
    rw [e]
    apply clauseP_sound
    rw [List.all_eq_true] at h4
    apply h4
    rw [rowsM_eq]
    exact List.mem_map_of_mem hd
  · have hc : ∀ s ∈ [4, 8, 12, 16], collOK U.1 U.2 s = true := by
      simp [c4, c8, c12, c16]
    rcases lt_or_gt_of_ne hne with lt | gt
    · exact coll_good U hc i i' j lt
    · rw [Finset.pair_comm]
      exact coll_good U hc i' i j gt

/-- Base leaf: a verified witness, or direct falsification of a row clause. -/
def leafBase (M H : ℕ × ℕ) : Bool := rob0F M H || rowsM.any (falsB M)

theorem leafBase_sound (M H : ℕ × ℕ) (h : leafBase M H = true) :
    Direct (PHP 5 4) (denP iv54 M) ∨ RobS (PHP 5 4) 0 (denP iv54 M) := by
  simp only [leafBase, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inr (rob0F_sound M H h)
  · left
    rw [List.any_eq_true, rowsM_eq] at h
    obtain ⟨c, hc, hf⟩ := h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact ⟨d.toFinset, rowLL_php d hd, falsB_sound iv54 d M hf⟩

/-! Untrusted witness proposer (never needs a proof). -/

def unitRows (U : ℕ × ℕ) : ℕ × ℕ :=
  rowsM.foldl (fun U c =>
    let fp := freeM c.1 U.2
    bif bnz fp && Nat.beq (Nat.land fp (fp - 1)) 0 then (Nat.lor U.1 fp, U.2) else U) U

def colsProp (U : ℕ × ℕ) : ℕ × ℕ :=
  (U.1, Nat.lor U.2
    (Nat.lor (Nat.lor (Nat.lor (Nat.shiftRight U.1 4) (Nat.shiftRight U.1 8))
        (Nat.lor (Nat.shiftRight U.1 12) (Nat.shiftRight U.1 16)))
      (Nat.land (Nat.lor (Nat.lor (Nat.shiftLeft U.1 4) (Nat.shiftLeft U.1 8))
        (Nat.lor (Nat.shiftLeft U.1 12) (Nat.shiftLeft U.1 16))) M20)))

def passF : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, U => U
  | f+1, U => passF f (colsProp (unitRows U))

def stepF (H : ℕ × ℕ) (v : ℕ) : ℕ × ℕ := passF 2 (H.1, Nat.lor H.2 (Nat.shiftLeft 1 v))

/-! Assembly through the generic Lemma R-cores (no cores needed for the base). -/

def vars54 : List (Fin 5 × Fin 4) :=
  (List.ofFn (fun i : Fin 5 => List.ofFn (fun j : Fin 4 => (i, j)))).flatten

theorem mem_vars54 : ∀ v : Fin 5 × Fin 4, v ∈ vars54 := by decide +kernel

def negF : Finset (Literal (Fin 5 × Fin 4)) := Finset.univ.filter (fun l => l.2 = false)

theorem negF_cover : ∀ m : Literal (Fin 5 × Fin 4), m ∈ negF ∨ negLit m ∈ negF := by
  decide +kernel

theorem negF_nocomp : ∀ t ∈ negF, negLit t ∉ negF := by decide +kernel

theorem php_not_direct_empty : ¬ Direct (PHP 5 4) ∅ := by
  rintro ⟨D, hD, h⟩
  rcases hD with ⟨i, rfl⟩ | ⟨i, i', j, -, rfl⟩
  · simpa using h ((i, 0), true) (by simp)
  · simpa using h ((i, j), false) (by simp)

/-- The leaf property obtained from the enumeration. -/
def BaseLeaf (M : ℕ × ℕ) : Prop := ∃ H, leafBase M H = true

theorem base_main_of_covered (hcov : Covered iv54 BaseLeaf vars54 5 (0, 0)) :
    ∀ T : Finset (Literal (Fin 5 × Fin 4)), T ⊆ negF → T.card ≤ 5 →
      Direct (PHP 5 4) ↑T ∨
        (∃ B ∈ (∅ : Finset (Finset (Literal (Fin 5 × Fin 4)))), B ⊆ T) ∨
        RobS (PHP 5 4) 0 ↑T := by
  intro T hT hc
  have hneg : ∀ t ∈ T, t.2 = false := fun t ht => by
    have := hT ht; simpa [negF] using this
  obtain ⟨M, ⟨H, hleaf⟩, hM1, hM2⟩ :=
    hcov (T.image Prod.fst) (fun v _ => mem_vars54 v) (le_trans Finset.card_image_le hc)
  have eq : denP iv54 M = ↑T := by
    ext ⟨v, b⟩
    simp only [denP, Set.mem_setOf_eq, Finset.mem_coe]
    cases b
    · simp only [cond_false]
      rw [hM2]
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
      constructor
      · rintro ⟨w, hw, e⟩
        have e' := iv54_inj e
        subst e'
        obtain ⟨t, ht, ht1⟩ := Finset.mem_image.mp hw
        have ht2 := hneg t ht
        have : t = (w, false) := Prod.ext ht1 ht2
        exact this ▸ ht
      · intro h
        exact ⟨v, Finset.mem_image.mpr ⟨(v, false), h, rfl⟩, rfl⟩
    · simp only [cond_true, hM1, Nat.zero_testBit, Bool.false_eq_true, false_iff]
      intro h
      exact absurd (hneg _ h) (by simp)
  rcases leafBase_sound M H hleaf with r | r
  · left; rwa [eq] at r
  · right; right; rwa [eq] at r

/-- Base robustness of PHP(5,4) from a covering enumeration (via Lemma R-cores). -/
theorem php54_rob5_of_covered (hcov : Covered iv54 BaseLeaf vars54 5 (0, 0)) :
    RobS (PHP 5 4) 5 ∅ :=
  rob_cores_root negF negF_cover negF_nocomp ∅ 5 (by simp) (by simp) php_not_direct_empty
    (base_main_of_covered hcov)

end PHP54

end PEqualNP.Outside.L_pcx_726
