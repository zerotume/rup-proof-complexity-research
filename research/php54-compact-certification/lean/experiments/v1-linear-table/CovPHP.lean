import PHPFast
import MaskCores
import CovGeneric

/-!
PHP(5,4) instance of the generic coverage verifier (independent study, Claude,
2026-12-03). PHP-specific; contains no certificate data.

* `reps`: verbatim copy of the release catalog representatives (KernelCoverageData).
* Symmetries: grid permutations `(ep, eh) ∈ S5 × S4`, given by index into two tables of
  permutation codes (3 bits per pigeon image, 2 bits per hole image). Table entries
  are checked to be permutations once (`decide`), in the generated file.
* `GLm54`: the 45 PHP clauses as masks (rows, then collisions `i < r`, hole `j`).
* Leaf test: the trusted PHP witness check `rob0F` on the negated clause, with an
  untrusted unit-propagation proposer (`passF`).
-/

namespace PEqualNP.Outside.L_pcx_726

open PEqualNP.ProofComplexity PEqualNP.Search

section CovPHP

/-- Verbatim copy of the release definition (KernelCoverageData). -/
def reps : Finset (Clause (Fin 5 × Fin 4)) := {{((4,1),false),((4,2),false),((4,3),false)},{((3,3),true),((4,1),false),((4,2),false)},{((3,3),false),((4,1),false),((4,2),false)},{((3,3),false),((4,0),true),((4,1),true),((4,2),true)},{((3,1),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)},{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)},{((2,3),true),((3,2),true),((3,3),true),((4,1),false)},{((2,3),true),((3,2),false),((4,1),false)},{((2,3),false),((3,2),false),((4,1),false)},{((0,0),true),((0,1),true),((0,2),true),((0,3),true)},{((0,0),false),((1,0),false)}}

/-- Masks of `reps`, in the same order. -/
def catM54 : List (ℕ × ℕ) :=
  [(0,917504),(32768,393216),(0,425984),(458752,32768),(974848,0),(968704,0),(51200,131072),
   (2048,147456),(0,149504),(15,0),(0,17)]

def collLL : List (List (Literal (Fin 5 × Fin 4))) :=
  (List.finRange 5).flatMap fun i => (List.finRange 5).flatMap fun r =>
    if i < r then (List.finRange 4).map fun j => [((i, j), false), ((r, j), false)] else []

def GLL : List (List (Literal (Fin 5 × Fin 4))) := rowLL ++ collLL

def GLm54 : List (ℕ × ℕ) :=
  [(15,0),(240,0),(3840,0),(61440,0),(983040,0),(0,17),(0,34),(0,68),(0,136),(0,257),(0,514),
   (0,1028),(0,2056),(0,4097),(0,8194),(0,16388),(0,32776),(0,65537),(0,131074),(0,262148),
   (0,524296),(0,272),(0,544),(0,1088),(0,2176),(0,4112),(0,8224),(0,16448),(0,32896),
   (0,65552),(0,131104),(0,262208),(0,524416),(0,4352),(0,8704),(0,17408),(0,34816),(0,65792),
   (0,131584),(0,263168),(0,526336),(0,69632),(0,139264),(0,278528),(0,557056)]

theorem GLm54_eq : GLm54 = GLL.map (fun d => (mP iv54 d, mN iv54 d)) := by decide +kernel

theorem GLL_php : ∀ d ∈ GLL, d.toFinset ∈ PHP 5 4 := by
  intro d hd
  rcases List.mem_append.mp hd with h | h
  · exact rowLL_php d h
  · simp only [collLL, List.mem_flatMap, List.mem_finRange, true_and] at h
    obtain ⟨i, r, hr⟩ := h
    split at hr
    · rename_i hir
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr
      refine Or.inr ⟨i, r, j, ne_of_lt hir, ?_⟩
      simp
    · simp at hr

/-- Pigeon image `p` of a pigeon-permutation code, hole image `h` of a hole code. -/
def fpc (pc p : ℕ) : ℕ := Nat.land (Nat.shiftRight pc (3 * p)) 7
def fhc (hc h : ℕ) : ℕ := Nat.land (Nat.shiftRight hc (2 * h)) 3

/-- Bit targets of the grid permutation: bit `4p+h` goes to `4·fp(p) + fh(h)`. -/
def tgtOf (pc hc : ℕ) : List ℕ :=
  (List.range 20).map (fun i => 4 * fpc pc (Nat.div i 4) + fhc hc (Nat.mod i 4))

def sym54 (PT HT : List ℕ) (c : ℕ) : Option (List ℕ) :=
  match nth? PT (Nat.mod c 120) with
  | none => none
  | some pc =>
    match nth? HT (Nat.div c 120) with
    | none => none
    | some hc => some (tgtOf pc hc)

/-- Trusted leaf test: a verified PHP witness for the negated clause. -/
def leafB54 (A : ℕ × ℕ) : Bool := rob0F (A.2, A.1) (passF 2 (A.2, A.1))

def spec54 (PT HT : List ℕ) (TR : ℕ) (tbl : List ℕ) : CovSpec :=
  { n := 20, SR := 2880, TR := TR, CR := 16, sym := sym54 PT HT, catM := catM54,
    GLm := GLm54, leafB := leafB54, tbl := tbl }

theorem iv54_lt (v : Fin 5 × Fin 4) : iv54 v < 20 := by
  have := v.1.isLt; have := v.2.isLt; simp only [iv54]; omega

theorem iv54_surj : ∀ i < 20, ∃ v : Fin 5 × Fin 4, iv54 v = i := by
  intro i hi
  exact ⟨(⟨i / 4, by omega⟩, ⟨i % 4, by omega⟩), by simp only [iv54]; omega⟩

theorem perm_of_code {k : ℕ} (f : ℕ → ℕ) (h1 : ∀ i : Fin k, f i < k)
    (h2 : ∀ i j : Fin k, f i = f j → i = j) :
    ∃ e : Equiv.Perm (Fin k), ∀ i : Fin k, (e i).val = f i := by
  let g : Fin k → Fin k := fun i => ⟨f i, h1 i⟩
  have inj : Function.Injective g := fun i j e => h2 i j (congrArg Fin.val e)
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj), fun i => rfl⟩

theorem mem_orbit_self {M : Clause (Fin 5 × Fin 4)} (h : M ∈ reps) :
    M ∈ RUPResearch.CatalogCoverage.OrbitCatalog reps := by
  refine ⟨M, h, Equiv.refl _, Equiv.refl _, ?_⟩
  ext l
  rw [mem_clause_iff]
  simp

theorem ok54 (PT HT : List ℕ) (TR : ℕ) (tbl : List ℕ)
    (hPT : ∀ pc ∈ PT, (∀ i : Fin 5, fpc pc i < 5) ∧ ∀ i j : Fin 5, fpc pc i = fpc pc j → i = j)
    (hHT : ∀ hc ∈ HT, (∀ i : Fin 4, fhc hc i < 4) ∧ ∀ i j : Fin 4, fhc hc i = fhc hc j → i = j) :
    CovOK (spec54 PT HT TR tbl) (PHP 5 4) (RUPResearch.CatalogCoverage.OrbitCatalog reps)
      iv54 vars54 where
  hL0 := mem_vars54
  hinj := iv54_inj
  hlt := iv54_lt
  hsurj := iv54_surj
  hsym := by
    intro c tgt h
    simp only [spec54, sym54] at h
    split at h
    · cases h
    · rename_i pc hpc
      split at h
      · cases h
      · rename_i hc hhc
        cases h
        obtain ⟨ep, hep⟩ := perm_of_code (fpc pc) (hPT pc (nth?_mem hpc)).1 (hPT pc (nth?_mem hpc)).2
        obtain ⟨eh, heh⟩ := perm_of_code (fhc hc) (hHT hc (nth?_mem hhc)).1 (hHT hc (nth?_mem hhc)).2
        refine ⟨by simp [tgtOf, spec54], Equiv.prodCongr ep eh,
          L_meta_9208.Renaming.formula_php ep eh, fun M hM => ⟨?_, ?_⟩, ?_⟩
        · exact RUPResearch.CatalogCoverage.orbit_map reps ep eh hM
        · rw [Equiv.prodCongr_symm]
          exact RUPResearch.CatalogCoverage.orbit_map reps ep.symm eh.symm hM
        · rintro ⟨p, q⟩
          have hp := p.isLt
          have hq := q.isLt
          have hi : iv54 (p, q) < 20 := iv54_lt _
          simp only [tgtOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
            Option.map_some, Option.getD_some, Equiv.prodCongr_apply, Prod.map_apply]
          simp only [iv54, hep, heh]
          have e1 : Nat.div (4 * p.val + q.val) 4 = p.val := by
            show (4 * p.val + q.val) / 4 = p.val; omega
          have e2 : Nat.mod (4 * p.val + q.val) 4 = q.val := by
            show (4 * p.val + q.val) % 4 = q.val; omega
          rw [e1, e2]
  hcat := by
    have h : ∀ m ∈ catM54, decC iv54 vars54 m ∈ reps := by decide +kernel
    intro m hm
    exact mem_orbit_self (h m hm)
  hGL := by
    intro c hc
    simp only [spec54] at hc
    rw [GLm54_eq] at hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    refine ⟨d.toFinset, GLL_php d hd, fun l => ?_⟩
    rw [denP_masks iv54 iv54_inj d]
    simp
  hleaf := by
    intro A h
    simp only [spec54, leafB54] at h
    apply not_rup_of_rob0
    rw [← denP_swap iv54 mem_vars54 A]
    exact rob0F_sound _ _ h

end CovPHP

end PEqualNP.Outside.L_pcx_726
