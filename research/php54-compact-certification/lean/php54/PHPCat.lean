import PHPFast
import MaskCores

/-!
PHP(5,4) + one extra clause: leaf checks and assembly through Lemma R-cores
(independent study, Claude, 2026-12-03). PHP-specific; contains no data.
Trusted: `witX` (shared PHP witness + extra clause check), `directX`, core
containment. Untrusted proposers: `passX`, `stepX`.
-/

namespace PEqualNP.Outside.L_pcx_726

open PEqualNP.ProofComplexity PEqualNP.Search

section PHPCat

theorem drop54c (d : ℕ) (hd : d < vars54.length) :
    vars54.drop d = vars54[d] :: vars54.drop (d + 1) := List.drop_eq_getElem_cons hd

theorem negF_neg : ∀ t ∈ negF, t.2 = false := by
  intro t ht; simpa [negF] using ht

/-- The PHP part of `rob0F` as per-clause facts (same checks as `rob0F_sound`). -/
theorem rob0F_parts (S U : ℕ × ℕ) (h : rob0F S U = true) :
    bsub S.1 U.1 = true ∧ bsub S.2 U.2 = true ∧ bdisj U.1 U.2 = true ∧
      ∀ D ∈ PHP 5 4, ClauseGood D (denP iv54 U) := by
  simp only [rob0F, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, c4⟩, c8⟩, c12⟩, c16⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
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

/-- Trusted: `U` is a PHP witness and also good for the extra clause `c`. -/
def witX (c M U : ℕ × ℕ) : Bool := rob0F M U && clauseP U c

theorem witX_sound (C : Clause (Fin 5 × Fin 4)) (cL : List (Literal (Fin 5 × Fin 4)))
    (hC : C = cL.toFinset) (c : ℕ × ℕ) (hc : c = (mP iv54 cL, mN iv54 cL)) (M U : ℕ × ℕ)
    (h : witX c M U = true) : RobS (insert C (PHP 5 4)) 0 (denP iv54 M) := by
  simp only [witX, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, hG⟩ := rob0F_parts M U h.1
  apply rob0_of_goods iv54 M U h1 h2 h3
  intro D hD
  rcases hD with hD | hD
  · rw [hD, hC]
    have h' : clauseP U (mP iv54 cL, mN iv54 cL) = true := by rw [← hc]; exact h.2
    exact clauseP_sound iv54 cL U h'
  · exact hG D hD

/-- Trusted: `M` directly falsifies the extra clause or a row clause. -/
def directX (c M : ℕ × ℕ) : Bool := falsB M c || rowsM.any (falsB M)

theorem directX_sound (C : Clause (Fin 5 × Fin 4)) (cL : List (Literal (Fin 5 × Fin 4)))
    (hC : C = cL.toFinset) (c : ℕ × ℕ) (hc : c = (mP iv54 cL, mN iv54 cL)) (M : ℕ × ℕ)
    (h : directX c M = true) : Direct (insert C (PHP 5 4)) (denP iv54 M) := by
  simp only [directX, Bool.or_eq_true] at h
  rcases h with h | h
  · refine ⟨C, Set.mem_insert _ _, ?_⟩
    rw [hC]
    rw [hc] at h
    exact falsB_sound iv54 cL M h
  · rw [List.any_eq_true, rowsM_eq] at h
    obtain ⟨c', hc', hf⟩ := h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc'
    exact ⟨d.toFinset, Set.mem_insert_of_mem _ (rowLL_php d hd), falsB_sound iv54 d M hf⟩

/-! Untrusted proposer including the extra clause. -/

def passX (c : ℕ × ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, U => U
  | f+1, U => passX c f (colsProp (unitRows (unitOne c U)))

def stepX (c H : ℕ × ℕ) (v : ℕ) : ℕ × ℕ := passX c 2 (H.1, Nat.lor H.2 (Nat.shiftLeft 1 v))

/-! Cores, stored as masks of negated variables. -/

def coreOfMask (m : ℕ) : List (Literal (Fin 5 × Fin 4)) :=
  (vars54.filter (fun v => m.testBit (iv54 v))).map (fun v => (v, false))

theorem coreOfMask_neg (m : ℕ) : ∀ l ∈ coreOfMask m, l.2 = false := by
  intro l hl
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hl
  rfl

theorem vars54_nodup : vars54.Nodup := by decide +kernel

theorem coreOfMask_nodup (m : ℕ) : (coreOfMask m).Nodup :=
  List.Nodup.map (fun a b h => congrArg Prod.fst h) (vars54_nodup.filter _)

theorem coreOfMask_sub (m : ℕ) (M : ℕ × ℕ) (h : bsub m M.2 = true) :
    ∀ l ∈ coreOfMask m, l ∈ denP iv54 M := by
  intro l hl
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
  have hb : m.testBit (iv54 v) = true := by simpa using (List.mem_filter.mp hv).2
  show M.2.testBit (iv54 v) = true
  exact bsub_sound h _ hb

def coresOf (cores : List ℕ) : Finset (Finset (Literal (Fin 5 × Fin 4))) :=
  ((cores.map coreOfMask).map List.toFinset).toFinset

/-! Leaf checks. -/

def leafX (c : ℕ × ℕ) (cores : List ℕ) (M H : ℕ × ℕ) : Bool :=
  witX c M H || witX c M (passX c 3 H) || directX c M || cores.any (fun m => bsub m M.2)

def leafE (c M H : ℕ × ℕ) : Bool :=
  witX c M H || witX c M (passX c 3 H) || directX c M

def leafCat (spec : List ((ℕ × ℕ) × List ℕ)) (M H : ℕ × ℕ) : Bool :=
  spec.all (fun e => leafX e.1 e.2 M H)

theorem leafX_sound (C : Clause (Fin 5 × Fin 4)) (cL : List (Literal (Fin 5 × Fin 4)))
    (hC : C = cL.toFinset) (c : ℕ × ℕ) (hc : c = (mP iv54 cL, mN iv54 cL)) (cores : List ℕ)
    (M H : ℕ × ℕ) (h : leafX c cores M H = true) :
    Direct (insert C (PHP 5 4)) (denP iv54 M) ∨
      (∃ B ∈ coresOf cores, ↑B ⊆ denP iv54 M) ∨ RobS (insert C (PHP 5 4)) 0 (denP iv54 M) := by
  simp only [leafX, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inr (Or.inr (witX_sound C cL hC c hc M H h))
  · exact Or.inr (Or.inr (witX_sound C cL hC c hc M _ h))
  · exact Or.inl (directX_sound C cL hC c hc M h)
  · right; left
    rw [List.any_eq_true] at h
    obtain ⟨m, hm, hb⟩ := h
    refine ⟨(coreOfMask m).toFinset,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨coreOfMask m, List.mem_map.mpr ⟨m, hm, rfl⟩, rfl⟩),
      ?_⟩
    intro l hl
    exact coreOfMask_sub m M hb l (List.mem_toFinset.mp (Finset.mem_coe.mp hl))

theorem leafE_sound (C : Clause (Fin 5 × Fin 4)) (cL : List (Literal (Fin 5 × Fin 4)))
    (hC : C = cL.toFinset) (c : ℕ × ℕ) (hc : c = (mP iv54 cL, mN iv54 cL))
    (M H : ℕ × ℕ) (h : leafE c M H = true) :
    Direct (insert C (PHP 5 4)) (denP iv54 M) ∨ RobS (insert C (PHP 5 4)) 0 (denP iv54 M) := by
  simp only [leafE, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact Or.inr (witX_sound C cL hC c hc M H h)
  · exact Or.inr (witX_sound C cL hC c hc M _ h)
  · exact Or.inl (directX_sound C cL hC c hc M h)

/-- Depth-5 robustness of PHP(5,4) + `C` via Lemma R-cores, from one shared main
enumeration (`hcov`) and one escape check (`hesc`). -/
theorem rob5_cat (spec : List ((ℕ × ℕ) × List ℕ)) (C : Clause (Fin 5 × Fin 4))
    (cL : List (Literal (Fin 5 × Fin 4))) (hC : C = cL.toFinset) (hcL : cL ≠ [])
    (c : ℕ × ℕ) (hc : c = (mP iv54 cL, mN iv54 cL)) (cores : List ℕ)
    (hmem : (c, cores) ∈ spec) (hnz : ∀ bl ∈ cores.map coreOfMask, bl ≠ [])
    (hcov : Covered iv54 (fun M => ∃ H, leafCat spec M H = true) vars54 5 (0, 0))
    (hesc : escAllB iv54 (leafE c) (stepX c) vars54 5 (cores.map coreOfMask) = true) :
    RobS (insert C (PHP 5 4)) 5 ∅ := by
  refine rob_cores_root negF negF_cover negF_nocomp (coresOf cores) 5 ?_ ?_ ?_ ?_
  · intro B hB n hn T hT hcard hneg
    unfold coresOf at hB
    obtain ⟨bl, hbl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hB)
    have hn' : n ∈ bl := List.mem_toFinset.mp hn
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp hbl
    have hk : T.card ≤ 5 - (coreOfMask m).length := by
      rw [← List.toFinset_card_of_nodup (coreOfMask_nodup m)]; omega
    exact esc_of_covered iv54 iv54_inj vars54 mem_vars54 negF negF_neg _ (coreOfMask m)
      (coreOfMask_neg m) n hn' _
      (escAll_sound iv54 (leafE c) (stepX c) vars54 5 _ hesc _ hbl n hn')
      (fun M ⟨H, h⟩ => leafE_sound C cL hC c hc M H h) T hT hk hneg
  · intro B hB
    unfold coresOf at hB
    obtain ⟨bl, hbl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hB)
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil bl (hnz bl hbl)
    exact ⟨l, List.mem_toFinset.mpr hl⟩
  · rintro ⟨D, hD, h⟩
    rcases hD with hD | hD
    · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil cL hcL
      have := h l (by rw [hD, hC]; exact List.mem_toFinset.mpr hl)
      simp at this
    · exact php_not_direct_empty ⟨D, hD, h⟩
  · apply main_of_covered iv54 iv54_inj vars54 mem_vars54 negF negF_neg (coresOf cores) _ 5 hcov
    rintro M ⟨H, h⟩
    simp only [leafCat, List.all_eq_true] at h
    exact leafX_sound C cL hC c hc cores M H (h (c, cores) hmem)

end PHPCat

end PEqualNP.Outside.L_pcx_726
